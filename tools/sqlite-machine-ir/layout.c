/* Build with the stock amalgamation on the include path, using -fsyntax-only.
 * The private layouts depend on the configuration and libc headers. */
#include "sqlite3.c"
#include <stddef.h>
_Static_assert(SQLITE_VERSION_NUMBER == 3054001, "SQLite 3.54.1");
_Static_assert(sizeof(int) == 4 && sizeof(long) == 8 && sizeof(void*) == 8, "LP64");
_Static_assert(sizeof(sqlite3_str) == 32 && _Alignof(sqlite3_str) == 8, "sqlite3_str");
_Static_assert(offsetof(sqlite3_str, nChar) == 24 && sizeof(((sqlite3_str*)0)->nChar) == 4, "nChar");
_Static_assert(sizeof(sqlite3_file) == 8 && _Alignof(sqlite3_file) == 8, "sqlite3_file");
_Static_assert(sizeof(MemJournal) == 80 && _Alignof(MemJournal) == 8, "MemJournal");
_Static_assert(offsetof(sqlite3_file, pMethods) == 0 && offsetof(MemJournal, pMethod) == 0, "header");
_Static_assert(offsetof(MemJournal, pFirst) == 16, "pFirst");
_Static_assert(sizeof(FilePoint) == 16 && _Alignof(FilePoint) == 8, "FilePoint");
_Static_assert(offsetof(FilePoint, pChunk) == 8, "pChunk");
_Static_assert(sizeof(FileChunk) == 16 && _Alignof(FileChunk) == 8, "FileChunk");
_Static_assert(offsetof(FileChunk, pNext) == 0, "pNext");
_Static_assert(offsetof(MemJournal, endpoint) == 24 && offsetof(FilePoint, iOffset) == 0, "iOffset");
_Static_assert(sizeof(sqlite3_int64) == 8 && _Alignof(sqlite3_int64) == 8, "sqlite3_int64");
_Static_assert(_Generic((sqlite_int64*)0, sqlite3_int64*: 1, default: 0), "sqlite_int64");
_Static_assert(sizeof(sqlite3_mutex) == 40 && _Alignof(sqlite3_mutex) == 8, "sqlite3_mutex");
_Static_assert(sizeof(pthread_mutex_t) == 40 && _Alignof(pthread_mutex_t) == 8, "pthread_mutex_t");
_Static_assert(offsetof(sqlite3_mutex, mutex) == 0, "mutex");
