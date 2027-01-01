#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <assert.h>
#include <limits.h>
#include <string.h>
#include "shared_ffi_fns.h"
#include "buffer_manager.h"

// NOTE: These constants are strongly bound
#define NUM_BUFFERS 256
#define BUFFER_HEADER_SIZE 4
// Assert that number of buffers is less than or equal (2^(BUFFER_HEADER_SIZE * 8))
#if NUM_BUFFERS > (1 << (BUFFER_HEADER_SIZE * 8))
#error "NUM_BUFFERS must be less than 2^(BUFFER_HEADER_SIZE * 8)"
#endif

// A registered buffer and the number of bytes allocated for it
struct buffer_entry
{
  char *data;
  size_t length;
};

static struct buffer_entry buffer_registry[NUM_BUFFERS]; // Simple buffer registry

void get_buffer_by_id(const int buffer_id, const long length, char *out_buffer)
{
  // First, check that the buffer index is valid
  if (buffer_id < 0 || buffer_id >= NUM_BUFFERS)
  {
    DEBUG_PRINTF("get_buffer_by_id: Invalid buffer ID %d\n", buffer_id);
    return;
  }

  // Next, try to retrieve the buffer
  char *buffer_entry = buffer_registry[buffer_id].data;
  if (buffer_entry == NULL)
  {
    DEBUG_PRINTF("get_buffer_by_id: No buffer found for ID %d\n", buffer_id);
    return;
  }

  // We have a valid buffer, so we can copy "length" bytes into the output buffer
  if (out_buffer == NULL)
  {
    DEBUG_PRINTF("get_buffer_by_id: Invalid parameters (length: %zu, out_buffer: %p)\n", length, out_buffer);
    return;
  }

  // Never read past what was stored; a bad request still releases the buffer
  if (length < 0 || (size_t)length > buffer_registry[buffer_id].length)
  {
    DEBUG_PRINTF("get_buffer_by_id: Requested %ld bytes from buffer ID %d of %zu bytes\n",
                 length, buffer_id, buffer_registry[buffer_id].length);
  }
  else
  {
    DEBUG_PRINTF("get_buffer_by_id: Copying %ld bytes from buffer ID %d\n", length, buffer_id);
    memcpy(out_buffer, buffer_entry, (size_t)length);
    DEBUG_PRINTF("get_buffer_by_id: Successfully copied data to output buffer\n");
  }
  // Free the old buffer
  free(buffer_entry);
  buffer_entry = NULL;
  buffer_registry[buffer_id].data = NULL; // Clear the registry entry
  buffer_registry[buffer_id].length = 0;
}

int find_first_free_buffer()
{
  // Iterate through the buffer registry to find the first free slot
  for (int i = 0; i < NUM_BUFFERS; i++)
  {
    if (buffer_registry[i].data == NULL)
    {
      DEBUG_PRINTF("find_first_free_buffer: Found free buffer at ID %d\n", i);
      return i; // Return the index of the first free buffer
    }
  }

  DEBUG_PRINTF("find_first_free_buffer: No free buffers available\n");
  return -1; // Return -1 if no free buffers are found
}

int set_new_buffer(const long length, char *const buffer)
{
  // Validate input parameters
  if (length <= 0 || buffer == NULL)
  {
    DEBUG_PRINTF("set_new_buffer: Invalid parameters (length: %ld, buffer: %p)\n", length, buffer);
    return -1; // Error code for invalid parameters
  }

  // Check for available buffer slots
  int next_buffer_id = find_first_free_buffer();
  if (next_buffer_id < 0)
  {
    DEBUG_PRINTF("set_new_buffer: No free buffer slots available\n");
    return -2; // Error code for no free buffers
  }

  // Record the buffer and how many bytes it holds
  buffer_registry[next_buffer_id].data = buffer;
  buffer_registry[next_buffer_id].length = (size_t)length;

  DEBUG_PRINTF("set_new_buffer: Successfully allocated new buffer with ID %d and size %ld\n", next_buffer_id, length);

  return next_buffer_id; // Return the ID of the newly created buffer
}

void ffiget_buffer_by_id(const char *in, const long in_length, char *ret, const long ret_length)
{
  DEBUG_PRINTF("ffiget_buffer_by_id: Starting buffer retrieval\n");

  // Validate input parameters
  if (in_length != BUFFER_HEADER_SIZE || ret_length <= 0)
  {
    DEBUG_PRINTF("ffiget_buffer_by_id: Invalid input parameters (in_length: %ld, out_length: %ld)\n", in_length, ret_length);
    return;
  }

  // Extract buffer ID from the input
  int buffer_id = qword_to_int((unsigned char *)in);
  DEBUG_PRINTF("ffiget_buffer_by_id: Buffer ID requested: %d\n", buffer_id);

  // Retrieve the buffer and copy it to the output
  get_buffer_by_id(buffer_id, ret_length, ret);
}

/**
 * Function to read from a FILE* stream until EOF via buffered I/O.
 * Returns:
 *
 * 0x00 = Success
 * 0xe0 = Buffer overflow (should not happen with proper sizing)
 * 0xed = Failed to read from file properly
 * 0xee = Buffer reallocation error
 * 0xef = Failed to allocate initial buffer
 *
 * Note: On error, *buffer is set to NULL and any allocated memory is freed.
 */
uint8_t read_until_eof(FILE *file, size_t INITIAL_BUFFER_SIZE, char **buffer, size_t *total_read)
{
  // Input validation
  if (file == NULL || buffer == NULL || total_read == NULL)
  {
    DEBUG_PRINTF("read_until_eof: Invalid input parameters\n");
    if (buffer != NULL)
      *buffer = NULL;
    if (total_read != NULL)
      *total_read = 0;
    return FAILED_TO_ALLOCATE_BUFFER;
  }

  // Ensure minimum buffer size
  if (INITIAL_BUFFER_SIZE < 64)
  {
    INITIAL_BUFFER_SIZE = 64;
  }

  size_t buffer_size = INITIAL_BUFFER_SIZE;
  *total_read = 0;
  *buffer = malloc(buffer_size);

  if (*buffer == NULL)
  {
    DEBUG_PRINTF("read_until_eof: Failed to allocate initial buffer of size %zu\n", buffer_size);
    return FAILED_TO_ALLOCATE_BUFFER;
  }

  size_t bytes_read;
  while ((bytes_read = fread(
              *buffer + *total_read,         // Start writing at the start of the buffer + any offset for what we've already read
              1,                             // Read 1 byte at a time
              buffer_size - *total_read - 1, // Read all the way to the end of the buffer - the items already read - 1 for null terminator
              file)) > 0)
  {
    *total_read += bytes_read;

    // Check if we need to resize the buffer
    if (*total_read + 1 > buffer_size)
    {
      // This should never happen, but just in case
      DEBUG_PRINTF("read_until_eof: Buffer overflow detected\n");
      free(*buffer);
      *buffer = NULL;
      return BUFFER_OVERFLOW;
    }
    else if (*total_read >= (buffer_size - 1))
    {
      buffer_size *= 2;
      DEBUG_PRINTF("read_until_eof: Resizing buffer from %zu to %zu bytes\n", buffer_size / 2, buffer_size);
      // Resize and reallocate (safely moves the ptrs)
      char *new_buffer = realloc(*buffer, buffer_size);

      // Checks if realloc fails
      if (new_buffer == NULL)
      {
        DEBUG_PRINTF("read_until_eof: Failed to reallocate buffer to %zu bytes\n", buffer_size);
        // Ptr wasn't properly moved, so we need to free the old buffer
        free(*buffer);
        *buffer = NULL;
        return FAILED_TO_REALLOC_BUFFER;
      }

      // Update the buffer ptr, (realloc already freed the old buffer)
      *buffer = new_buffer;
    }
  }

  // Handle errors in fread
  if (ferror(file))
  {
    DEBUG_PRINTF("read_until_eof: Error reading from file\n");
    free(*buffer);
    *buffer = NULL;
    return FAILED_TO_READ_FILE;
  }

  // Null-terminate the buffer
  (*buffer)[*total_read] = '\0';

  return SUCCESS;
}

/**
 * Hands a malloc'd buffer of [length] bytes to the registry and writes the
 * buffered-output header for it to [out]. Takes ownership: the buffer is
 * freed on any failure.
 * Returns the status code it wrote.
 */
uint8_t set_new_buffer_with_header(char *buffer, size_t length, char *out, const long out_length)
{
  if (out == NULL || out_length < BUFFERED_OUTPUT_HEADER_LENGTH)
  {
    DEBUG_PRINTF("set_new_buffer_with_header: Output buffer too small for the header\n");
    free(buffer);
    return INSUFFICIENT_OUTPUT;
  }

  uint8_t code = SUCCESS;
  int buffer_id = -1;
  if (buffer == NULL)
  {
    code = FAILED_TO_ALLOCATE_BUFFER;
  }
  else if (length > UINT32_MAX)
  {
    code = NEED_MORE_THAN_32_BITS_FOR_LENGTH;
  }
  else if ((buffer_id = set_new_buffer((long)length, buffer)) < 0)
  {
    code = FAILED_TO_ALLOCATE_BUFFER;
  }

  if (code != SUCCESS)
  {
    DEBUG_PRINTF("set_new_buffer_with_header: Failed with status %d\n", code);
    free(buffer);
    out[BUFFERED_OUTPUT_CODE_START] = (char)code;
    return code;
  }

  out[BUFFERED_OUTPUT_CODE_START] = SUCCESS;
  int_to_qword((int)length, (unsigned char *)&out[BUFFERED_OUTPUT_LENGTH_START]);
  int_to_qword(buffer_id, (unsigned char *)&out[BUFFERED_OUTPUT_BUFFER_ID_START]);
  DEBUG_PRINTF("set_new_buffer_with_header: Stored %zu bytes in buffer %d\n", length, buffer_id);
  return SUCCESS;
}
