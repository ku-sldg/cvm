# bpar FFI: review findings, what is fixed and what is known

Dated 2027-01-01. Covers the C and CakeML stubs that run a `bpar` branch in a
child CVM: the "Parallel branches" section of `stubs/FFI/sys_ffi.c`,
`c_spawn_par_process` and `c_collect_par_process` in `stubs/FFI/SysFFI.cml`,
and their callers in `stubs/IO_Axioms.cml`.

That code was reviewed at commit `5244fcd`. The review is
[`bpar-ffi-review.md`](bpar-ffi-review.md) in this directory, unchanged from
when it was written, and it produced twelve findings. This file records which
are fixed by the change it accompanies and which are left. Finding numbers
here are the review's, and each section below summarizes the finding of the
same number there; the review has the reproduction and a proposed fix for
each.

Two things to know when reading the review now:

- Its line numbers are for `5244fcd`. The code has since moved: the shared
  teardown is `collect_child_output`, and the buffer header is written by
  `set_new_buffer_with_header` in `buffer_manager.c`.
- It cites an earlier review of the rest of `stubs/FFI` as "the first
  review". That document is not in this repository.

Context for the severities: `cvm` is a one-shot command. The request supplies
the Copland term, so whoever submits it chooses how many `bpar` nodes there
are and how they nest. The request does not choose a child's command line,
which is built from the parent's own configuration; it reaches a child only
on stdin.

## Fixed here

| # | Finding | Fix |
|---|---------|-----|
| 1 | `SIGPIPE` killed the parent (exit 141) when a child exited before reading a request larger than the pipe | `write_all` ignores `SIGPIPE` for the write and restores it; the failure is `EPIPE` and is reported. Also covers the ASP path, which shares `write_all`. |
| 4 | A child outlived a parent whose first branch failed, and went on to run its ASPs | An exit handler sends `SIGTERM` to each uncollected child and reaps it. See the limits below. |
| 6 | A failed branch was reported as "Unknown Error thrown from c_collect_par_process" | `c_collect_par_process` keeps the FFI status text. See the rest of finding 6 below. |
| 9 | With the handle table full, spawn forked the child anyway, then waited for it to run its whole branch before reporting the error | The table is checked before the fork. On spawn's error paths a running child is stopped before it is reaped. |
| 12 | `waitpid` not retried on `EINTR`; spawn's comment said it returns at once; status 0xe6 undocumented | All three. |

The first nit of the review's finding 12 (a failed `fdopen` leaked the pipe
and the child) was already fixed on the `bpar` branch before this change.

Each of 1, 4, 6 and 9 was reproduced again with the built binary before the
fix, following the review, and shown gone after it. Runs that succeed give byte-identical output before and
after.

## Known, not fixed

Severities are the review's.

### 2. No limit on the child CVMs one request can start (Medium)

Every `bpar` forks a CVM, and a `bpar` in the second branch is run by that
child, which forks again. A term with N nested `bpar`s has N + 1 CVM processes
alive at once. Growth is linear in the size of the term, one process per
`bpar`, but nothing bounds it, and the per-process table of 64 does not: it
counts only one process's own live branches.

Left because the fix is a design choice: a budget passed down to each child,
or a limit on the term checked before it runs.

### 3. No timeout when collecting a branch (Medium)

Collect reads the child's stdout to EOF and waits for it to exit, with no
deadline. A child that hangs, or that leaves a background process holding its
stdout, hangs the parent. The ASP path has the same gap.

Left because a deadline is a policy decision that should cover both paths.

### 4. Limits of the exit handler

- An ASP the child is already running is not stopped; it finishes. Only the
  steps the child had not yet started are prevented.
- A child's own children are not reached. A child stopped by a signal does not
  run its exit handler.
- Nothing runs if the parent itself is killed by a signal.

Stopping the whole subtree needs process groups or a signal handler in every
CVM. Process groups would also stop children from receiving the terminal's
Ctrl-C, so this wants a design, not a patch.

### 5. The manifest is on the child's command line (Low)

A child is started like a top-level CVM, with its manifest as one `--manifest`
argument. A manifest over the operating system's argument limit (about 1 MiB
in total on macOS; 128 KiB for one argument on Linux) makes `execv` fail, so
`bpar` fails for a manifest that works without it. The manifest and the ASP
directory are also visible in the process list.

The manifest comes from the operator, not the request. With finding 1 fixed
this is a reported error.

### 6. The rest of the error reporting (Low)

- A child that exits non-zero is reported with `FILE_CLOSE_ERROR` (0xff), and
  a failed `waitpid` with `FILE_READ_ERROR` (0xfe); neither has its own code.
- A CVM that fails prints to stderr and exits 0 with empty stdout. The parent
  sees no output, which the buffer code reports as 0xef, "failed to allocate
  buffer". So a failed branch now reads "FFI call failed with status: 239".

The real reason reaches the user only because the child shares the parent's
stderr. A proper fix has a failing CVM exit non-zero, which is the front
end's convention and affects every caller.

### 7. The child is found by path at spawn time (Low)

`self_exe_path` asks the operating system for the executable's path at each
spawn and runs whatever is there then. Replacing the file during a run mixes
versions. On Linux, `readlink` of `/proc/self/exe` gives a path ending in
" (deleted)" once the file is replaced, and a result truncated at
`PATH_MAX - 1` is not detected.

Left because the clean fix, `execv` on `/proc/self/exe` itself, is
Linux-only and was not tested here.

### 8. Deadlock if a child writes before it has read its input (Low)

Spawn writes the whole request before anything reads the child's stdout. A
child that wrote more than a pipe of output first would block, and so would
the parent. A CVM child reads stdin to EOF before it writes, so this cannot
happen today. A consequence that does apply: for a request larger than the
pipe, spawn blocks until the child has read it.

### 9. Handles are bare slot numbers (Low)

A slot is reused after its branch is collected, so a second collect on an old
handle would return another branch's output. Generated code uses each handle
once. The table also caps one process at 64 live branches.

### 10. Spawn writes no status when its output array is short (Low, latent)

With fewer than 5 bytes of output, `ffispawn_par_process` returns without
writing, and a zero-filled array reads as "success, handle 0". The CakeML
wrapper always passes 5.

### 11. `fprintf` and `strerror` in the child after `fork` (Low)

If `execv` fails, the child calls both before `_exit`. Neither is
async-signal-safe, and once a remote call has been made the process has
ZeroMQ's threads, so in principle the child could deadlock on a lock another
thread held at the fork. `ffiexec_process_io` has the same lines.

Left because the safe form, `write` with a fixed string, loses the path and
the reason text, which is how "Argument list too long" was diagnosed for
finding 5. Worth deciding once for both functions.

### 12. Remaining minor items

- The output length is checked against `UINT32_MAX`; the CakeML decoder may
  need `INT32_MAX`. Only matters for output between 2 and 4 GiB.
- `qword_to_int` in `shared_ffi_fns.c` shifts a byte of 0x80 or more into the
  sign bit, which is undefined behavior. Every caller range-checks the result.
- The result of `fcntl` is ignored when the child's stdout pipe is marked
  close-on-exec.

## What held up

From the review's section of the same name:

- Argument decoding: 9000 random and malformed payloads to
  `ffispawn_par_process` under AddressSanitizer and UBSan gave no memory
  errors.
- No shell: arguments reach the child through `execv` as separate strings.
- A later child does not inherit an earlier branch's stdout pipe.
