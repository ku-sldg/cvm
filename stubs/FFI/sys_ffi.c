#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <assert.h>
#include <limits.h>
#include <string.h>
#include <errno.h>
#include <unistd.h>
#include <sys/wait.h>
#include <fcntl.h>
#include <signal.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif
#include "shared_ffi_fns.h"
#include "buffer_manager.h"

#define PATH_ERROR 0xe1
#define FORK_ERROR 0xe2
#define PIPE_ERROR 0xe3

#define STDIN_WRITE_ERROR 0xe5
#define PAR_TABLE_ERROR 0xe6
#define INPUT_DECODE_ERROR 0xf2
#define FILE_READ_ERROR 0xfe
#define FILE_CLOSE_ERROR 0xff

/**
 * Write all bytes to a file descriptor, handling partial writes.
 * Returns 0 on success, -1 on failure.
 * SIGPIPE is ignored during the write, so a reader that is gone gives EPIPE
 * instead of killing us; it is restored after, as children inherit "ignored".
 */
static int write_all(int fd, const char *data, size_t len)
{
  struct sigaction ignore, previous;
  memset(&ignore, 0, sizeof ignore);
  ignore.sa_handler = SIG_IGN;
  sigemptyset(&ignore.sa_mask);
  int restore = (sigaction(SIGPIPE, &ignore, &previous) == 0);

  int result = 0;
  size_t total_written = 0;
  while (total_written < len)
  {
    ssize_t n = write(fd, data + total_written, len - total_written);
    if (n < 0)
    {
      if (errno == EINTR)
        continue; // Retry on interrupt
      DEBUG_PRINTF("write_all: write() failed: %s\n", strerror(errno));
      result = -1;
      break;
    }
    total_written += (size_t)n;
  }

  if (restore)
    sigaction(SIGPIPE, &previous, NULL);
  return result;
}

/**
 * Close a file descriptor and log any errors (best-effort).
 */
static void safe_close(int fd)
{
  if (fd >= 0 && close(fd) != 0)
  {
    DEBUG_PRINTF("safe_close: close(%d) failed: %s\n", fd, strerror(errno));
  }
}

/**
 * Reads a child's stdout to EOF, waits for the child, and writes the
 * buffered-output header for what it read to 'a'. Closes stdout_fd and reaps pid on every path.
 * A child that exits non-zero or is killed by a signal is FILE_CLOSE_ERROR.
 */
static void collect_child_output(const char *who, int stdout_fd, pid_t pid, char *a, const long alen)
{
  (void)who; // Only used in debug builds
  FILE *child_stdout = fdopen(stdout_fd, "r");
  if (child_stdout == NULL)
  {
    DEBUG_PRINTF("%s: fdopen failed on child stdout: %s\n", who, strerror(errno));
    safe_close(stdout_fd);
    while (waitpid(pid, NULL, 0) < 0 && errno == EINTR)
      ;
    a[BUFFERED_OUTPUT_CODE_START] = FILE_READ_ERROR;
    return;
  }

  char *buffer = NULL;
  size_t output_length = 0;
  uint8_t out_code = read_until_eof(child_stdout, 4096, &buffer, &output_length);
  DEBUG_PRINTF("%s: Read %zu bytes from child stdout\n", who, output_length);

  // fclose also closes the underlying fd
  fclose(child_stdout);

  int status = 0;
  pid_t wp;
  do
  {
    wp = waitpid(pid, &status, 0);
  } while (wp < 0 && errno == EINTR);

  if (wp < 0)
  {
    DEBUG_PRINTF("%s: waitpid failed: %s\n", who, strerror(errno));
    free(buffer);
    a[BUFFERED_OUTPUT_CODE_START] = FILE_READ_ERROR;
    return;
  }

  if ((WIFEXITED(status) && WEXITSTATUS(status) != 0) || WIFSIGNALED(status))
  {
    DEBUG_PRINTF("%s: Child failed with wait status %d\n", who, status);
    free(buffer);
    a[BUFFERED_OUTPUT_CODE_START] = FILE_CLOSE_ERROR;
    return;
  }

  if (out_code != SUCCESS)
  {
    DEBUG_PRINTF("%s: Error reading child output: %d\n", who, out_code);
    free(buffer);
    a[BUFFERED_OUTPUT_CODE_START] = (char)out_code;
    return;
  }

  set_new_buffer_with_header(buffer, output_length, a, alen);
}

/**
 * FFI function to spawn a process, send input on its stdin, close the write
 * end of the pipe (allowing the process to finish reading), and then read
 * the process's stdout output.
 *
 * Input encoding (in commandIn, total length clen):
 * [  ProcessPathLength : 4 Bytes (big-endian) ;
 *    ProcessPath       : ProcessPathLength Bytes ;
 *    ArgString         : remaining bytes (clen - 4 - ProcessPathLength)
 * ]
 *
 * Output format in buffer 'a':
 * [  Success_Code  : 1 Byte ;
 *    OutputLength  : 4 Bytes (big-endian) ;
 *    OutputBuffId  : 4 Bytes (big-endian) ;
 * ]
 *
 * Return codes:
 * 0x00 = Success
 * 0xe1 = Invalid path (must be absolute, no '..' allowed)
 * 0xe2 = Fork failed
 * 0xe3 = Pipe creation failed
 * 0xe4 = Exec failed (child could not execute process)
 * 0xe5 = Failed to write input to child stdin
 * 0xf1 = Output too large (>UINT32_MAX bytes)
 * 0xf2 = Input decoding error (malformed input buffer)
 * 0xfe = General I/O / read error
 * 0xff = Command execution failed (non-zero exit)
 * 0xed-0xef = Buffer allocation/read errors
 */
void ffiexec_process_io(const char *commandIn, const long clen, char *a, const long alen)
{
  const uint8_t RESPONSE_CODE_START = 0;
  const uint8_t HEADER_LENGTH = BUFFERED_OUTPUT_HEADER_LENGTH;

  const uint8_t INPUT_PATH_LEN_SIZE = 4; // 4 bytes for process path length

  // ---------- Input validation ----------
  if (commandIn == NULL || a == NULL || alen < HEADER_LENGTH || clen <= 0)
  {
    DEBUG_PRINTF("ffiexec_process_io: Invalid input parameters\n");
    DEBUG_PRINTF("ffiexec_process_io: commandIn: %p, clen: %ld, a: %p, alen: %ld\n",
                 (const void *)commandIn, clen, (void *)a, alen);
    if (a != NULL && alen >= 1)
    {
      a[RESPONSE_CODE_START] = FILE_READ_ERROR;
    }
    return;
  }

  // Zero-initialize the output header
  memset(a, 0, (size_t)alen);

  // ---------- Decode input: extract process path and arg string ----------
  if ((size_t)clen < INPUT_PATH_LEN_SIZE)
  {
    DEBUG_PRINTF("ffiexec_process_io: Input too short to contain path length header\n");
    a[RESPONSE_CODE_START] = INPUT_DECODE_ERROR;
    return;
  }

  // Read process path length (big-endian, 4 bytes)
  int process_path_len = qword_to_int((unsigned char *)commandIn);
  if (process_path_len <= 0)
  {
    DEBUG_PRINTF("ffiexec_process_io: Invalid process path length: %d\n", process_path_len);
    a[RESPONSE_CODE_START] = INPUT_DECODE_ERROR;
    return;
  }

  size_t path_end = (size_t)INPUT_PATH_LEN_SIZE + (size_t)process_path_len;
  if (path_end > (size_t)clen)
  {
    DEBUG_PRINTF("ffiexec_process_io: Process path length (%d) exceeds input buffer (clen=%ld)\n",
                 process_path_len, clen);
    a[RESPONSE_CODE_START] = INPUT_DECODE_ERROR;
    return;
  }

  // Extract a null-terminated copy of the process path
  char *process_path = malloc((size_t)process_path_len + 1);
  if (process_path == NULL)
  {
    DEBUG_PRINTF("ffiexec_process_io: Failed to allocate process path buffer\n");
    a[RESPONSE_CODE_START] = FAILED_TO_ALLOCATE_BUFFER;
    return;
  }
  memcpy(process_path, commandIn + INPUT_PATH_LEN_SIZE, (size_t)process_path_len);
  process_path[process_path_len] = '\0';

  // The remaining bytes are the argument / stdin input string
  const char *arg_str = commandIn + path_end;
  size_t arg_str_len = (size_t)clen - path_end;

  DEBUG_PRINTF("ffiexec_process_io: Process path: %s\n", process_path);
  DEBUG_PRINTF("ffiexec_process_io: Arg string length: %zu\n", arg_str_len);

  // ---------- Validate process path ----------
  if (process_path[0] != '/' || strstr(process_path, "..") != NULL)
  {
    DEBUG_PRINTF("ffiexec_process_io: Invalid path (must be absolute, no '..'): %s\n", process_path);
    free(process_path);
    a[RESPONSE_CODE_START] = PATH_ERROR;
    return;
  }

  // ---------- Create pipes ----------
  int stdin_pipe[2];  // Parent writes to [1], child reads from [0]
  int stdout_pipe[2]; // Child writes to [1], parent reads from [0]

  if (pipe(stdin_pipe) != 0)
  {
    DEBUG_PRINTF("ffiexec_process_io: Failed to create stdin pipe: %s\n", strerror(errno));
    free(process_path);
    a[RESPONSE_CODE_START] = PIPE_ERROR;
    return;
  }

  if (pipe(stdout_pipe) != 0)
  {
    DEBUG_PRINTF("ffiexec_process_io: Failed to create stdout pipe: %s\n", strerror(errno));
    safe_close(stdin_pipe[0]);
    safe_close(stdin_pipe[1]);
    free(process_path);
    a[RESPONSE_CODE_START] = PIPE_ERROR;
    return;
  }

  // ---------- Fork ----------
  pid_t pid = fork();
  if (pid < 0)
  {
    DEBUG_PRINTF("ffiexec_process_io: fork() failed: %s\n", strerror(errno));
    safe_close(stdin_pipe[0]);
    safe_close(stdin_pipe[1]);
    safe_close(stdout_pipe[0]);
    safe_close(stdout_pipe[1]);
    free(process_path);
    a[RESPONSE_CODE_START] = FORK_ERROR;
    return;
  }

  if (pid == 0)
  {
    // ===== CHILD PROCESS =====
    // Redirect stdin to read end of stdin_pipe
    close(stdin_pipe[1]); // Close write end (parent uses this)
    if (dup2(stdin_pipe[0], STDIN_FILENO) < 0)
    {
      _exit(127);
    }
    close(stdin_pipe[0]);

    // Redirect stdout to write end of stdout_pipe
    close(stdout_pipe[0]); // Close read end (parent uses this)
    if (dup2(stdout_pipe[1], STDOUT_FILENO) < 0)
    {
      _exit(127);
    }
    close(stdout_pipe[1]);

    // Execute the process (no shell involved — direct exec)
    execl(process_path, process_path, (char *)NULL);

    // If execl returns, it failed.
    // Note: The error message is written to the child's stderr, which is not
    // redirected or captured and therefore will appear on the parent's stderr.
    fprintf(stderr, "ffiexec_process_io: execl failed for '%s': %s\n",
            process_path, strerror(errno));
    _exit(127);
  }

  // ===== PARENT PROCESS =====
  // Close pipe ends we don't use
  safe_close(stdin_pipe[0]);  // We don't read from child's stdin
  safe_close(stdout_pipe[1]); // We don't write to child's stdout

  // We no longer need the path string
  free(process_path);
  process_path = NULL;

  // ---------- Write arg_str to child's stdin, then close ----------
  if (arg_str_len > 0)
  {
    if (write_all(stdin_pipe[1], arg_str, arg_str_len) != 0)
    {
      DEBUG_PRINTF("ffiexec_process_io: Failed to write input to child stdin\n");
      safe_close(stdin_pipe[1]);
      safe_close(stdout_pipe[0]);
      // Attempt to reap the child to avoid zombie
      waitpid(pid, NULL, 0);
      a[RESPONSE_CODE_START] = STDIN_WRITE_ERROR;
      return;
    }
  }

  // Close write end → sends EOF to the child's stdin
  safe_close(stdin_pipe[1]);

  // ---------- Read child's stdout, wait for it, and write the output header ----------
  collect_child_output("ffiexec_process_io", stdout_pipe[0], pid, a, alen);
}

/* ── Parallel branches ─────────────────────────────────────────────────────
 * A bpar branch runs in a child CVM: this same executable, started with the
 * arguments the caller gives and fed its request on stdin. The child's stdout
 * pipe and pid wait here until the parent collects the branch; the handle
 * the parent holds is the slot. The table belongs to one process.
 * ────────────────────────────────────────────────────────────────────────── */
#define PAR_MAX 64

struct par_handle { int in_use; int fd; pid_t pid; };
static struct par_handle par_handles[PAR_MAX];

/* Stops a child CVM and reaps it. Reaches that process only: not its own
 * children, nor an ASP it is running. */
static void par_stop(pid_t pid)
{
  kill(pid, SIGTERM);
  while (waitpid(pid, NULL, 0) < 0 && errno == EINTR)
    ;
}

/* At exit, stops branches that were started and never collected. */
static void par_stop_uncollected(void)
{
  for (int i = 0; i < PAR_MAX; i++)
    if (par_handles[i].in_use)
    {
      par_stop(par_handles[i].pid);
      par_handles[i].in_use = 0;
    }
}

static int par_has_free_slot(void)
{
  for (int i = 0; i < PAR_MAX; i++)
    if (!par_handles[i].in_use) return 1;
  return 0;
}

/* Returns the new handle, or -1 if the table is full. */
static int par_put(int fd, pid_t pid)
{
  static int exit_handler_set = 0;
  if (!exit_handler_set)
  {
    atexit(par_stop_uncollected);
    exit_handler_set = 1;
  }
  for (int i = 0; i < PAR_MAX; i++)
    if (!par_handles[i].in_use)
    {
      par_handles[i] = (struct par_handle){ 1, fd, pid };
      return i;
    }
  return -1;
}

static int par_take(int handle, int *fd, pid_t *pid)
{
  if (handle < 0 || handle >= PAR_MAX || !par_handles[handle].in_use) return -1;
  *fd = par_handles[handle].fd;
  *pid = par_handles[handle].pid;
  par_handles[handle].in_use = 0;
  return 0;
}

/* The running executable's path, so a child is always this same CVM. */
static int self_exe_path(char *buf, size_t len)
{
#ifdef __APPLE__
  uint32_t size = (uint32_t)len;
  if (_NSGetExecutablePath(buf, &size) != 0) return -1;
  char *real = realpath(buf, NULL);
  if (real == NULL) return -1;
  if (strlen(real) >= len) { free(real); return -1; }
  strcpy(buf, real);
  free(real);
  return 0;
#else
  ssize_t n = readlink("/proc/self/exe", buf, len - 1);
  if (n < 0) return -1;
  buf[n] = '\0';
  return 0;
#endif
}

#define PAR_MAX_ARGS 32

static void par_free_args(char **args, int n)
{
  for (int i = 0; i < n; i++) free(args[i]);
}

/* ffispawn_par_process
 * Input:  [ NArgs : 4 bytes (big-endian) ;
 *           ( ArgLen : 4 bytes ; Arg : ArgLen bytes ) * NArgs ;
 *           Input : remaining bytes ]
 * Output: [ SuccessCode : 1 byte ; Handle : 4 bytes (big-endian) ]
 * Forks a child CVM with the given arguments, writes Input to its stdin and
 * records its stdout pipe and pid under a new handle. Does not wait for the
 * child to finish.
 * 0xe6 (PAR_TABLE_ERROR) = the handle table is full; from collect, no branch
 * is behind the handle. */
void ffispawn_par_process(const char *commandIn, const long clen, char *a, const long alen)
{
  if (a == NULL || alen < 5) return;
  if (commandIn == NULL || clen < 4) { a[0] = INPUT_DECODE_ERROR; return; }

  const size_t len   = (size_t)clen;
  int          nargs = qword_to_int((unsigned char *)commandIn);
  if (nargs < 0 || nargs > PAR_MAX_ARGS) { a[0] = INPUT_DECODE_ERROR; return; }
  /* Checked before the fork, so a full table starts no child. */
  if (!par_has_free_slot()) { a[0] = PAR_TABLE_ERROR; return; }

  /* argv[0] is the executable; argv[1..nargs] are copies owned here. */
  char  *argv[PAR_MAX_ARGS + 2];
  char **args = argv + 1;
  size_t off  = 4;
  for (int i = 0; i < nargs; i++)
  {
    if (len - off < 4) { par_free_args(args, i); a[0] = INPUT_DECODE_ERROR; return; }
    int arg_len = qword_to_int((unsigned char *)commandIn + off);
    off += 4;
    if (arg_len < 0 || (size_t)arg_len > len - off ||
        memchr(commandIn + off, '\0', (size_t)arg_len) != NULL)
    {
      par_free_args(args, i);
      a[0] = INPUT_DECODE_ERROR;
      return;
    }
    args[i] = malloc((size_t)arg_len + 1);
    if (args[i] == NULL) { par_free_args(args, i); a[0] = FAILED_TO_ALLOCATE_BUFFER; return; }
    memcpy(args[i], commandIn + off, (size_t)arg_len);
    args[i][arg_len] = '\0';
    off += (size_t)arg_len;
  }
  const char *input     = commandIn + off;
  size_t      input_len = len - off;

  char self_path[PATH_MAX];
  if (self_exe_path(self_path, sizeof self_path) != 0)
  {
    par_free_args(args, nargs);
    a[0] = PATH_ERROR;
    return;
  }
  argv[0]         = self_path;
  argv[nargs + 1] = NULL;

  int stdin_pipe[2], stdout_pipe[2];
  if (pipe(stdin_pipe) != 0) { par_free_args(args, nargs); a[0] = PIPE_ERROR; return; }
  if (pipe(stdout_pipe) != 0)
  {
    safe_close(stdin_pipe[0]); safe_close(stdin_pipe[1]);
    par_free_args(args, nargs);
    a[0] = PIPE_ERROR;
    return;
  }

  pid_t pid = fork();
  if (pid < 0)
  {
    safe_close(stdin_pipe[0]); safe_close(stdin_pipe[1]);
    safe_close(stdout_pipe[0]); safe_close(stdout_pipe[1]);
    par_free_args(args, nargs);
    a[0] = FORK_ERROR;
    return;
  }

  if (pid == 0)
  {
    close(stdin_pipe[1]);
    if (dup2(stdin_pipe[0], STDIN_FILENO) < 0) _exit(127);
    close(stdin_pipe[0]);
    close(stdout_pipe[0]);
    if (dup2(stdout_pipe[1], STDOUT_FILENO) < 0) _exit(127);
    close(stdout_pipe[1]);
    execv(self_path, argv);
    fprintf(stderr, "ffispawn_par_process: execv failed for '%s': %s\n",
            self_path, strerror(errno));
    _exit(127);
  }

  par_free_args(args, nargs);
  safe_close(stdin_pipe[0]);
  safe_close(stdout_pipe[1]);
  fcntl(stdout_pipe[0], F_SETFD, FD_CLOEXEC); /* later children must not inherit it */

  if (input_len > 0 && write_all(stdin_pipe[1], input, input_len) != 0)
  {
    safe_close(stdin_pipe[1]); safe_close(stdout_pipe[0]);
    par_stop(pid);
    a[0] = STDIN_WRITE_ERROR;
    return;
  }
  safe_close(stdin_pipe[1]); /* EOF: the child can finish reading stdin */

  int handle = par_put(stdout_pipe[0], pid);
  if (handle < 0)
  {
    safe_close(stdout_pipe[0]);
    par_stop(pid);
    a[0] = PAR_TABLE_ERROR;
    return;
  }
  int_to_qword(handle, (unsigned char *)&a[1]);
  a[0] = SUCCESS;
  DEBUG_PRINTF("ffispawn_par_process: handle=%d pid=%d\n", handle, pid);
}

/* fficollect_par_process
 * Input:  [ Handle : 4 bytes (big-endian) ]
 * Output: buffer-manager header, as ffiexec_process_io.
 * Waits for the child behind Handle and returns its stdout. */
void fficollect_par_process(const char *commandIn, const long clen, char *a, const long alen)
{
  const uint8_t RESPONSE_CODE_START = 0;
  const uint8_t HEADER_LENGTH       = BUFFERED_OUTPUT_HEADER_LENGTH;

  if (commandIn == NULL || a == NULL || alen < HEADER_LENGTH || clen < 4)
  {
    if (a != NULL && alen >= 1) a[0] = INPUT_DECODE_ERROR;
    return;
  }
  memset(a, 0, (size_t)alen);

  int   handle = qword_to_int((unsigned char *)commandIn);
  int   pipe_read_fd;
  pid_t pid;
  if (par_take(handle, &pipe_read_fd, &pid) != 0)
  {
    DEBUG_PRINTF("fficollect_par_process: no branch behind handle=%d\n", handle);
    a[RESPONSE_CODE_START] = PAR_TABLE_ERROR;
    return;
  }
  DEBUG_PRINTF("fficollect_par_process: handle=%d fd=%d pid=%d\n", handle, pipe_read_fd, pid);

  collect_child_output("fficollect_par_process", pipe_read_fd, pid, a, alen);
}
