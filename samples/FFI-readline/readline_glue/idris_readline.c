#include "idris_readline.h"
#include <stdlib.h>
#include <string.h>

// Readline takes ownership of each non-null completion.
void *copyCompletion(char *text) {
  size_t size = strlen(text) + 1;
  char *copy = malloc(size);
  if (copy != NULL) {
    memcpy(copy, text, size);
  }
  return copy;
}

void idrisrl_setCompletion(rl_compentry_func_t *fn) {
  rl_completion_entry_function = fn;
}

char *getString(void *str) { return (char *)str; }

void *mkString(char *str) { return (void *)str; }

void *nullString() { return NULL; }

int isNullString(void *str) { return str == NULL; }
