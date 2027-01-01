# Review of the bpar FFI code in ~/cvm

Reviewed at commit 5244fcd (2026-12-30), the head of
`feature/bpar-parallel-subprocess` (ku-sldg/cvm#13). Scope is what that branch
adds to `stubs/FFI` for parallel branches: the "Parallel branches" section of
`sys_ffi.c` (lines 468-731), `c_spawn_par_process` and `c_collect_par_process`
in `SysFFI.cml`, and their two callers in `stubs/IO_Axioms.cml`.
`theories/IO_Utils.v`, `Monad.v`, `Impl.v` and `FrontEnd.v` were read for
context. The rest of `stubs/FFI` was covered by the earlier review
(`cvm-ffi.md`, at 43e89fb) and is referred to here as "the first review".

## Summary

Three findings can kill, hang or multiply the `cvm` process and were
reproduced, two of them with the built binary. The rest are lower-severity
robustness and error-reporting problems. Several repeat a pattern the first
review found in the ASP path, because the new code was modelled on it.

| # | Severity | Finding | Verified |
|---|----------|---------|----------|
| 1 | Medium | `SIGPIPE` kills the parent when a child does not read its request | run (binary) |
| 2 | Medium | No limit on the child CVMs one request can start | run (binary) |
| 3 | Medium | No timeout: a silent child hangs the parent forever | run (harness) |
| 4 | Low | A child outlives a failed parent and keeps running ASPs | run (binary) |
| 5 | Low | The child's configuration is on its command line, so a large manifest breaks `bpar` | run (binary) |
| 6 | Low | A failed branch is reported as "Unknown Error" | run (binary) |
| 7 | Low | The child is located by path at spawn time | run (binary, macOS) |
| 8 | Low | Deadlock when a child writes before it has read all its input | run (harness) |
| 9 | Low | Handles are bare slot numbers: reuse, a hard limit of 64, and a blocking error path | run (harness) |
| 10 | Low | Spawn does not write a status when the output array is short | run (harness) |
| 11 | Low | Child calls non-async-signal-safe functions after `fork` | run (binary) |
| 12 | Nit | Minor issues | reading |

"Verified" says how the finding was confirmed: "run (binary)" means reproduced
with the built `cvm`, "run (harness)" means reproduced by calling the C entry
points directly, "reading" means source inspection only.

Context that bounds the severities, as in the first review: `cvm` is a one-shot
CLI. The request supplies the Copland term, so whoever submits it chooses how
many `bpar` nodes there are and how they nest. The request does not choose a
child's command line: `FrontEnd.v:218-220` builds it from the parent's own
`--log_level`, manifest and `--asp_bin`. The request reaches a child only as
its stdin.

## How this was checked

On macOS (arm64, Apple clang 17.0.0).

- Harness: the unmodified `sys_ffi.c`, `buffer_manager.c` and
  `shared_ffi_fns.c` were linked into a program that calls
  `ffispawn_par_process`, `fficollect_par_process` and `ffiget_buffer_by_id`
  the way CakeML does. Because the stub starts the running executable, the
  harness is also the child and takes a mode argument (echo, exit without
  reading, sleep, fail, leave a background process). One build used
  AddressSanitizer and UBSan.
- Binary: `cvm` was built from the commit with `bake` and run against the
  `hashfile` ASP from `asp-libs` and two shell-script ASPs, one that fails and
  one that sleeps four seconds and then writes a marker file.

Not done: nothing was run on Linux, so the `/proc/self/exe` branch of
`self_exe_path` and the Linux limits quoted below are from reading. `bpar`
together with a remote dispatch (ZeroMQ threads present at the fork) was not
run. Whether two branches running at once can disturb ASPs that assume they
run alone was not examined. No fixes were written.

## Findings

### 1. `SIGPIPE` kills the parent when a child does not read its request (Medium)

`sys_ffi.c:617-624`

This is finding 2 of the first review in the new code. The parent writes the
whole request to the child's stdin with a blocking `write`. If the child exits
without draining the pipe, the write raises `SIGPIPE` and the parent dies.
Nothing ignores the signal, so the `STDIN_WRITE_ERROR` branch is not reached.

A child CVM reads its stdin before doing anything else, so this needs a child
in which the front end never runs. Finding 5 gives one: `execv` fails.

Reproduced with the harness (child exits at once, 1 MiB input: exit 141) and
with the binary, using a 1.4 MB manifest and a 300 KB request:

```
ffispawn_par_process: execv failed for '.../cvm': Argument list too long
exit=141
```

With a request that fits the pipe (64 KiB here) the same run returns an error
instead.

Fix: as for the ASP path. Ignore `SIGPIPE`, treat `EPIPE` as "child stopped
reading", and report the child's exit status.

### 2. No limit on the child CVMs one request can start (Medium)

`Impl.v:47`; `sys_ffi.c:588`

Every `bpar` forks a full CVM, and a `bpar` in the second branch is run by that
child, which forks again. Nothing bounds this. A term with N `bpar` nodes
nested on the second branch has N + 1 CVM processes alive at once, each of
which has parsed the manifest and its own request.

Reproduced with the binary: a term with 40 nested `bpar`s ran with a sampled
peak of 42 concurrent `cvm` processes (41 are expected; the extra one in the
sample was not explained) and succeeded.

The 64-entry table (finding 9) does not help: it is per process and counts only
that process's own live branches, which in this shape is one. Since the
requester picks the term, a request of ordinary size can start thousands of
processes and exhaust the user's process limit or memory, which affects the
host and not just this run.

Fix: give the run a budget. For example pass the remaining depth or count to
each child as an argument and refuse to spawn at zero, or reject terms over a
`bpar` limit before running them.

### 3. No timeout: a silent child hangs the parent forever (Medium)

`sys_ffi.c:678, 683`

This is the exec half of finding 4 of the first review. Collect reads the
child's stdout to EOF and then waits for its exit, with no deadline.

Reproduced with the harness, both ways the first review describes:

- a child that sleeps: collect did not return (killed after 8 s);
- a child that exits at once but leaves a background process holding its
  stdout: the same.

A child CVM runs ASPs and may dispatch to remote places, so it inherits every
hang those paths have, and the parent then hangs on top of it.

Fix: a deadline in collect, after which the child is killed and a distinct
timeout status returned.

### 4. A child outlives a failed parent and keeps running ASPs (Low)

`Impl.v:47-49`; `sys_ffi.c:626`

The child is started before the first branch runs. If the first branch fails,
the run ends without collect being called. Nothing kills the child, and the
table entry, the pipe and the process are simply abandoned when the parent
exits. The same holds if the parent is killed.

Reproduced with the binary, first branch a failing ASP and second branch the
slow one:

```
parent exit=0 after 0s
right after: marker=none  live cvm processes=1 (ppid of child: 1)
6s later:    marker=ran   live cvm processes=0
```

The orphan ran its ASP to completion four seconds after the protocol had
already failed. For measurement ASPs that is wasted work; for an ASP with an
effect (extending a register, signing) it is an action taken on behalf of a run
that no longer exists.

Fix: kill and reap every live child on the way out (an `atexit` handler over
the table), and on Linux also set `PR_SET_PDEATHSIG` in the child.

### 5. The child's configuration is on its command line, so a large manifest breaks `bpar` (Low)

`FrontEnd.v:218-220`; `sys_ffi.c:606`

The parent may be given its manifest as a file of any size, but it hands the
manifest to a child as one `--manifest` argument. Once that exceeds what
`execv` accepts (about 1 MiB in total on macOS; on Linux 128 KiB for a single
argument) the child cannot start.

Reproduced with the binary and a 1.4 MB manifest: a term with no `bpar` ran
normally, and the same manifest with a `bpar` failed with "Argument list too
long" (and, with a large request, finding 1).

The manifest comes from the operator, not the request, so this is a
limitation, not something a requester can trigger. Two side effects: the
manifest and ASP directory are visible to other local users in the process
list, and each level of nesting re-serialises and re-parses the manifest.

Fix: pass the manifest another way, for example as the path the parent was
given, or on an inherited descriptor.

### 6. A failed branch is reported as "Unknown Error" (Low)

`SysFFI.cml:73-76`; `sys_ffi.c:691-711`; `buffer_manager.c:74`

Three things combine so that the parent never says why a branch failed.

- The handler in `c_collect_par_process` has the defect of finding 10 of the
  first review, copied: it matches `SysFFI.Exception`, but
  `FFI.buffered_call` raises `FFI.Exception`, so every failure falls to the
  wildcard.
- A child that exits non-zero has its stdout discarded and is reported as
  0xff, `FILE_CLOSE_ERROR`.
- A CVM that fails prints to stderr and exits 0 with empty stdout.
  `set_new_buffer` refuses length 0, so that case is reported as 0xef, "failed
  to allocate buffer" (finding 7 of the first review).

Reproduced with the binary, second branch a failing ASP:

```
failhash: the real reason
Error in CVM Execution: dispatch_error: Unknown Error thrown from c_collect_par_process
```

The real reason appears only because the child shares the parent's stderr. A
caller that captures stdout alone sees nothing useful.

`c_spawn_par_process` does not have this problem; it raises its own exception
with the status code.

Fix: `handle FFI.Exception e => raise (Exception e)`, a status of its own for
"child failed", and have a failing CVM exit non-zero.

### 7. The child is located by path at spawn time (Low)

`sys_ffi.c:501-518, 569, 606`

`self_exe_path` asks the OS for the executable's path each time a branch is
spawned and then `execv`s whatever is at that path. The child is therefore the
file that is there at that moment, not the program that is running.

Reproduced on macOS with the binary: `cvm` was started through a symbolic
link, the link was pointed at a shell script while the parent waited for its
request, and the parent ran the script as its child and accepted its output.
(The parent rejects output with the wrong shape, but accepts raw values of the
right shape.)

This needs write access beside the binary, so it is not an escalation. It does
mean an upgrade in place during a run mixes versions. On Linux, from reading:
`readlink` of `/proc/self/exe` yields a path ending in " (deleted)" once the
file is replaced, so the child fails to start; a result truncated at
`PATH_MAX - 1` is not detected; and `/proc` must be mounted.

Fix: on Linux `execv("/proc/self/exe", ...)` directly, which runs the original
file even if the name has changed. Elsewhere, resolve the path once at startup.

### 8. Deadlock when a child writes before it has read all its input (Low)

`sys_ffi.c:617-624`; `SysFFI.cml:42-44`

This is finding 3 of the first review, and the split into spawn and collect
makes the window wider: nothing reads the child's stdout until collect, which
runs after the whole first branch. Spawn writes all of the input first. A
child that produces more than a pipe of output before it has consumed its
input blocks on stdout, and the parent is then blocked inside spawn.

Reproduced with the harness: an echoing child with 1 MiB of input never
returned from spawn; with 100 bytes it succeeded.

A CVM child reads stdin to EOF before it writes, so this does not occur today.
Two related points do apply today. Spawn does not "return at once", as its
comment says, for a request larger than the pipe: it blocks until the child
has read it. And a child whose response exceeds the pipe size sits blocked on
its last write until the parent gets round to collecting it, which is harmless
but means that branch is not finished in parallel.

Fix: as in the first review, one `poll` loop over both pipes, or hand the
input over as a file.

### 9. Handles are bare slot numbers: reuse, a hard limit of 64, and a blocking error path (Low)

`sys_ffi.c:474-498, 626-633`

- A handle is the index of a table slot and the slot is reused after collect.
  Reproduced with the harness: after handle 5 was collected and a new branch
  took slot 5, a second collect on the old handle returned the new branch's
  output with status 0. Generated code uses each handle once, so this needs a
  bug elsewhere to matter.
- The 65th branch live in one process fails with 0xe6. Reproduced. Reaching it
  needs 64 `bpar`s nested on the first branch.
- When the table is full, spawn has already started the child. It closes the
  read end and then calls `waitpid` with no kill, so the parent blocks for as
  long as that child takes before returning the error. The write-failure path
  at line 620 does the same.
- Out-of-range handles (-1, 64, 1000000, `INT_MAX`) are rejected with 0xe6.
  Reproduced; this part is correct.

Fix: add a generation count to the handle, kill the child on these error
paths, and check for a free slot before forking.

### 10. Spawn does not write a status when the output array is short (Low)

`sys_ffi.c:536`

With `alen < 5` the function returns without touching `a`. `FFI.call`
zero-fills the array and 0 means success, so the caller would read "success,
handle 0". Reproduced with the harness (`alen = 4`: status byte left at 0x00).
This is the general hazard the first review notes under finding 9. CakeML
passes 5 today, so it is latent.

Fix: write a failure status whenever `alen >= 1`, as `fficollect_par_process`
does.

### 11. Child calls non-async-signal-safe functions after `fork` (Low)

`sys_ffi.c:607-608`

This is finding 12 of the first review in the new code. After a failed `execv`
the child calls `fprintf` and `strerror`. Once a ZeroMQ socket exists the
parent has libzmq's threads, and a term that dispatches remotely before a
`bpar` forks in that state. The path is reached in practice: finding 5 prints
exactly this message. The child also inherits the full environment and every
descriptor that is not close-on-exec. The stdout pipes of other live branches
are marked close-on-exec (line 615), which is right.

Fix: `write(2)` with a fixed message.

### 12. Minor issues (Nit)

- `sys_ffi.c:669-674`: if `fdopen` fails, the descriptor is not closed and the
  child is not reaped.
- `sys_ffi.c:620, 630`: `waitpid` on the error paths is not retried on
  `EINTR`.
- `sys_ffi.c:712`: the length is checked against `UINT32_MAX` where the CakeML
  decoder needs `INT32_MAX` (finding 6 of the first review).
- `sys_ffi.c:657`: `qword_to_int` shifts a byte of 0x80 or more into the sign
  bit, which is undefined behaviour (finding 15 of the first review). UBSan
  reports it for a handle of -1. The range check that follows still rejects
  the value.
- `sys_ffi.c:24`: `PAR_TABLE_ERROR` (0xe6) is not in the status documentation,
  and 0xff and 0xfe are reused for "child failed" and "`waitpid` failed".
- `sys_ffi.c:615`: the result of `fcntl` is ignored.
- `SysFFI.cml:42-44`: the comment says spawn returns at once (see finding 8).

## What held up

- **Argument decoding.** 9000 random and malformed payloads were sent to
  `ffispawn_par_process` under AddressSanitizer and UBSan, including wild
  argument counts and lengths. About a quarter spawned a child and the rest
  were rejected; there were no memory errors. The bounds checks at lines
  541-558 are correct, and embedded NUL bytes are rejected.
- **No shell.** Arguments reach the child through `execv` as separate strings.
  Values such as `$(id)`, `;ls` and a string containing a space arrived
  unchanged and uninterpreted.
- **Descriptor hygiene between branches.** A later child does not inherit an
  earlier branch's stdout pipe, so one branch cannot hold another's pipe open.
- **The request cannot choose the child's arguments** (see the context above).
