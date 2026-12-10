/* Minimal SHA-256 (FIPS 180-4) for the CVM's provenance digests.
 * Self-contained; no external dependency. */
#ifndef CVM_SHA256_H
#define CVM_SHA256_H

#include <stddef.h>
#include <stdint.h>

#define SHA256_DIGEST_LEN 32

typedef struct {
  uint32_t state[8];
  uint64_t bitlen;
  uint8_t  buf[64];
  size_t   buflen;
} sha256_ctx;

void sha256_init(sha256_ctx *c);
void sha256_update(sha256_ctx *c, const uint8_t *data, size_t len);
void sha256_final(sha256_ctx *c, uint8_t out[SHA256_DIGEST_LEN]);

/* Base64 (RFC 4648, with padding). out must hold 4*ceil(len/3)+1 bytes. */
void base64_encode(const uint8_t *in, size_t len, char *out);

#endif
