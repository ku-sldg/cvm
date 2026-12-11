/* Minimal SHA-256 (FIPS 180-4) and base64 for the CVM's provenance digests (hash_ffi.c). */
#include "sha256.h"
#include <string.h>

static const uint32_t K[64] = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};

#define ROTR(x,n) (((x) >> (n)) | ((x) << (32 - (n))))
#define CH(x,y,z)  (((x) & (y)) ^ (~(x) & (z)))
#define MAJ(x,y,z) (((x) & (y)) ^ ((x) & (z)) ^ ((y) & (z)))
#define EP0(x) (ROTR(x,2) ^ ROTR(x,13) ^ ROTR(x,22))
#define EP1(x) (ROTR(x,6) ^ ROTR(x,11) ^ ROTR(x,25))
#define SIG0(x) (ROTR(x,7) ^ ROTR(x,18) ^ ((x) >> 3))
#define SIG1(x) (ROTR(x,17) ^ ROTR(x,19) ^ ((x) >> 10))

static void sha256_block(sha256_ctx *c, const uint8_t blk[64])
{
  uint32_t w[64], a, b, cc, d, e, f, g, h, t1, t2;
  int i;
  for (i = 0; i < 16; i++)
    w[i] = ((uint32_t)blk[4*i] << 24) | ((uint32_t)blk[4*i+1] << 16) |
           ((uint32_t)blk[4*i+2] << 8) | (uint32_t)blk[4*i+3];
  for (; i < 64; i++)
    w[i] = SIG1(w[i-2]) + w[i-7] + SIG0(w[i-15]) + w[i-16];
  a = c->state[0]; b = c->state[1]; cc = c->state[2]; d = c->state[3];
  e = c->state[4]; f = c->state[5]; g = c->state[6]; h = c->state[7];
  for (i = 0; i < 64; i++) {
    t1 = h + EP1(e) + CH(e,f,g) + K[i] + w[i];
    t2 = EP0(a) + MAJ(a,b,cc);
    h = g; g = f; f = e; e = d + t1; d = cc; cc = b; b = a; a = t1 + t2;
  }
  c->state[0] += a; c->state[1] += b; c->state[2] += cc; c->state[3] += d;
  c->state[4] += e; c->state[5] += f; c->state[6] += g; c->state[7] += h;
}

void sha256_init(sha256_ctx *c)
{
  c->state[0] = 0x6a09e667; c->state[1] = 0xbb67ae85; c->state[2] = 0x3c6ef372; c->state[3] = 0xa54ff53a;
  c->state[4] = 0x510e527f; c->state[5] = 0x9b05688c; c->state[6] = 0x1f83d9ab; c->state[7] = 0x5be0cd19;
  c->bitlen = 0;
  c->buflen = 0;
}

void sha256_update(sha256_ctx *c, const uint8_t *data, size_t len)
{
  while (len > 0) {
    size_t take = 64 - c->buflen;
    if (take > len) take = len;
    memcpy(c->buf + c->buflen, data, take);
    c->buflen += take; data += take; len -= take;
    if (c->buflen == 64) {
      sha256_block(c, c->buf);
      c->bitlen += 512;
      c->buflen = 0;
    }
  }
}

void sha256_final(sha256_ctx *c, uint8_t out[SHA256_DIGEST_LEN])
{
  int i;
  c->bitlen += (uint64_t)c->buflen * 8;
  c->buf[c->buflen++] = 0x80;
  if (c->buflen > 56) {
    while (c->buflen < 64) c->buf[c->buflen++] = 0;
    sha256_block(c, c->buf);
    c->buflen = 0;
  }
  while (c->buflen < 56) c->buf[c->buflen++] = 0;
  for (i = 7; i >= 0; i--) c->buf[c->buflen++] = (uint8_t)(c->bitlen >> (8*i));
  sha256_block(c, c->buf);
  for (i = 0; i < 8; i++) {
    out[4*i]   = (uint8_t)(c->state[i] >> 24);
    out[4*i+1] = (uint8_t)(c->state[i] >> 16);
    out[4*i+2] = (uint8_t)(c->state[i] >> 8);
    out[4*i+3] = (uint8_t)(c->state[i]);
  }
}

void base64_encode(const uint8_t *in, size_t len, char *out)
{
  static const char tbl[] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  size_t i, o = 0;
  for (i = 0; i + 2 < len; i += 3) {
    uint32_t v = ((uint32_t)in[i] << 16) | ((uint32_t)in[i+1] << 8) | in[i+2];
    out[o++] = tbl[(v >> 18) & 63]; out[o++] = tbl[(v >> 12) & 63];
    out[o++] = tbl[(v >> 6) & 63];  out[o++] = tbl[v & 63];
  }
  if (i < len) {
    uint32_t v = (uint32_t)in[i] << 16;
    if (i + 1 < len) v |= (uint32_t)in[i+1] << 8;
    out[o++] = tbl[(v >> 18) & 63]; out[o++] = tbl[(v >> 12) & 63];
    out[o++] = (i + 1 < len) ? tbl[(v >> 6) & 63] : '=';
    out[o++] = '=';
  }
  out[o] = '\0';
}
