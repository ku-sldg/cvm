/* CakeML FFI entry points for CVM side-car hashing.
 *
 * ffisha256_file
 *   Input:  the absolute path of a file (ilen bytes, not NUL-terminated).
 *   Output: [ Status : 1 byte ; Digest : 44 bytes base64 of the sha256 ]
 *           Status 0 = success, 1 = failure (unreadable path), 2 = output
 *           buffer too small.
 *   The digest is base64 so that it lands in RawEv exactly as the asp-libs
 *   `hashfile` ASP emits it, and compares equal under goldenbytes_appr. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "sha256.h"
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif
#ifdef __linux__
#include <unistd.h>
#endif

#define B64_DIGEST_LEN 44

/* Write status 0 and the base64 digest of `digest` into the FFI output. */
static void emit_digest(char *a, const uint8_t digest[SHA256_DIGEST_LEN])
{
  char b64[B64_DIGEST_LEN + 1];
  base64_encode(digest, SHA256_DIGEST_LEN, b64);
  a[0] = 0;
  memcpy(a + 1, b64, B64_DIGEST_LEN);
}

/* Base64 decode (RFC 4648 with or without padding) of `len` chars at `in`
   into `out` (must hold 3*len/4 bytes).  Returns the decoded length or -1. */
static long base64_decode(const char *in, size_t len, uint8_t *out)
{
  static int8_t rev[256];
  static int init = 0;
  if (!init) {
    const char *tbl = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    memset(rev, -1, sizeof rev);
    for (int i = 0; i < 64; i++) rev[(unsigned char)tbl[i]] = (int8_t)i;
    init = 1;
  }
  while (len > 0 && in[len - 1] == '=') len--;
  uint32_t acc = 0; int bits = 0; long o = 0;
  for (size_t i = 0; i < len; i++) {
    int8_t v = rev[(unsigned char)in[i]];
    if (v < 0) return -1;
    acc = (acc << 6) | (uint32_t)v; bits += 6;
    if (bits >= 8) { bits -= 8; out[o++] = (uint8_t)((acc >> bits) & 0xFF); }
  }
  return o;
}

static int sha256_path(const char *path, uint8_t out[SHA256_DIGEST_LEN])
{
  FILE *f = fopen(path, "rb");
  if (f == NULL) return -1;
  sha256_ctx c;
  sha256_init(&c);
  uint8_t buf[65536];
  size_t n;
  while ((n = fread(buf, 1, sizeof buf, f)) > 0) sha256_update(&c, buf, n);
  int bad = ferror(f);
  fclose(f);
  if (bad) return -1;
  sha256_final(&c, out);
  return 0;
}

void ffisha256_file(const char *in, const long ilen, char *a, const long alen)
{
  if (a == NULL || alen < 1) return;
  if (alen < 1 + B64_DIGEST_LEN) { a[0] = 2; return; }
  if (in == NULL || ilen <= 0 || ilen > 4096) { a[0] = 1; return; }
  /* The path must be absolute and free of ".." segments, as for ASP execution. */
  if (in[0] != '/') { a[0] = 1; return; }
  char *path = (char *)malloc((size_t)ilen + 1);
  if (path == NULL) { a[0] = 1; return; }
  memcpy(path, in, (size_t)ilen);
  path[ilen] = '\0';
  if (strstr(path, "/../") != NULL || strcmp(path + ilen - 3, "/..") == 0) { free(path); a[0] = 1; return; }
  uint8_t digest[SHA256_DIGEST_LEN];
  int rc = sha256_path(path, digest);
  free(path);
  if (rc != 0) { a[0] = 1; return; }
  char b64[B64_DIGEST_LEN + 1];
  base64_encode(digest, SHA256_DIGEST_LEN, b64);
  a[0] = 0;
  memcpy(a + 1, b64, B64_DIGEST_LEN);
}

/* ffisha256_bytes
 *   Input:  arbitrary bytes (ilen may be 0).
 *   Output: [ Status : 1 byte ; Digest : 44 bytes base64 ]                  */
void ffisha256_bytes(const char *in, const long ilen, char *a, const long alen)
{
  if (a == NULL || alen < 1) return;
  if (alen < 1 + B64_DIGEST_LEN) { a[0] = 2; return; }
  sha256_ctx c; uint8_t digest[SHA256_DIGEST_LEN];
  sha256_init(&c);
  if (ilen > 0 && in != NULL) sha256_update(&c, (const uint8_t *)in, (size_t)ilen);
  sha256_final(&c, digest);
  emit_digest(a, digest);
}

/* ffisha256_b64list
 *   Input:  base64 strings separated by '\n' (a RawEv, outermost first);
 *           each is decoded and the decoded bytes are hashed in order, the
 *           semantics of the asp-libs `hashevidence` ASP.
 *   Output: [ Status : 1 byte ; Digest : 44 bytes base64 ]
 *           Status 1 = an entry was not valid base64.                        */
void ffisha256_b64list(const char *in, const long ilen, char *a, const long alen)
{
  if (a == NULL || alen < 1) return;
  if (alen < 1 + B64_DIGEST_LEN) { a[0] = 2; return; }
  sha256_ctx c; uint8_t digest[SHA256_DIGEST_LEN];
  sha256_init(&c);
  long i = 0;
  while (i < ilen) {
    long j = i;
    while (j < ilen && in[j] != '\n') j++;
    size_t n = (size_t)(j - i);
    if (n > 0) {
      uint8_t *buf = (uint8_t *)malloc(n);
      if (buf == NULL) { a[0] = 1; return; }
      long d = base64_decode(in + i, n, buf);
      if (d < 0) { free(buf); a[0] = 1; return; }
      sha256_update(&c, buf, (size_t)d);
      free(buf);
    }
    i = j + 1;
  }
  sha256_final(&c, digest);
  emit_digest(a, digest);
}

/* ffisha256_self
 *   Input:  ignored.
 *   Output: [ Status : 1 byte ; Digest : 44 bytes base64 ] of the running
 *           executable, located through the OS and not through any path a
 *           caller supplied.                                                 */
void ffisha256_self(const char *in, const long ilen, char *a, const long alen)
{
  if (a == NULL || alen < 1) return;
  if (alen < 1 + B64_DIGEST_LEN) { a[0] = 2; return; }
  char path[4096];
#ifdef __APPLE__
  uint32_t sz = sizeof path;
  if (_NSGetExecutablePath(path, &sz) != 0) { a[0] = 1; return; }
#elif defined(__linux__)
  ssize_t n = readlink("/proc/self/exe", path, sizeof path - 1);
  if (n < 0) { a[0] = 1; return; }
  path[n] = '\0';
#else
  a[0] = 1; return;
#endif
  uint8_t digest[SHA256_DIGEST_LEN];
  if (sha256_path(path, digest) != 0) { a[0] = 1; return; }
  emit_digest(a, digest);
}

/* ffib64_encode
 *   Input:  arbitrary bytes.
 *   Output: [ Status : 1 byte ; Base64 : 4*ceil(ilen/3) bytes ]              */
void ffib64_encode(const char *in, const long ilen, char *a, const long alen)
{
  if (a == NULL || alen < 1) return;
  long need = 4 * ((ilen + 2) / 3);
  if (alen < 1 + need) { a[0] = 2; return; }
  char *tmp = (char *)malloc((size_t)need + 1);
  if (tmp == NULL) { a[0] = 1; return; }
  base64_encode((const uint8_t *)(in == NULL ? "" : in), (size_t)(ilen < 0 ? 0 : ilen), tmp);
  a[0] = 0;
  memcpy(a + 1, tmp, (size_t)need);
  free(tmp);
}
