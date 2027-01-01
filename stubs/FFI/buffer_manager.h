#ifndef BUFFER_MANAGER_H
#define BUFFER_MANAGER_H

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

// Status codes of the buffer functions; FFI callers pass them through.
#define SUCCESS 0x00
#define BUFFER_OVERFLOW 0xe0
#define FAILED_TO_READ_FILE 0xed
#define FAILED_TO_REALLOC_BUFFER 0xee
#define FAILED_TO_ALLOCATE_BUFFER 0xef
#define INSUFFICIENT_OUTPUT 0xf0
#define NEED_MORE_THAN_32_BITS_FOR_LENGTH 0xf1

void get_buffer_by_id(const int buffer_id, const long length, char *out_buffer);

int set_new_buffer(const long length, char *const buffer);

void ffiget_buffer_by_id(const char *in, const long in_length, char *ret, const long ret_length);

// Output of an FFI call whose result waits in a buffer (FFI.buffered_call):
// [ StatusCode : 1 byte ; Length : 4 bytes ; BufferId : 4 bytes ] (big-endian)
#define BUFFERED_OUTPUT_CODE_START 0
#define BUFFERED_OUTPUT_LENGTH_START 1
#define BUFFERED_OUTPUT_BUFFER_ID_START 5
#define BUFFERED_OUTPUT_HEADER_LENGTH 9

uint8_t set_new_buffer_with_header(char *buffer, size_t length, char *out, const long out_length);

uint8_t read_until_eof(FILE *file, size_t INITIAL_BUFFER_SIZE, char **buffer, size_t *total_read);

#endif
