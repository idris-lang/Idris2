#pragma once

#include <stdio.h> // Readline requires FILE.

#include <readline/readline.h>

void idrisrl_setCompletion(rl_compentry_func_t *fn);
void *copyCompletion(char *text);

char *getString(void *str);
void *mkString(char *str);
void *nullString();
int isNullString(void *str);
