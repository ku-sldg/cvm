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

#define B64_DIGEST_LEN 44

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
