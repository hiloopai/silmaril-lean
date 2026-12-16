/* Compile with -fsyntax-only against the existing pinned amalgamation.
   Check the C types and offsets used by the LLVM annotations. */
#include "sqlite3.c"

#define PROTO(fn, type) \
  _Static_assert(__builtin_types_compatible_p(__typeof__(&(fn)), type), #fn)
#define EXTENT(type, size, align) \
  _Static_assert(sizeof(type) == (size) && _Alignof(type) == (align), #type)
#define FIELD(type, field, offset, member_type) \
  _Static_assert(__builtin_offsetof(type, field) == (offset) && \
                 __builtin_types_compatible_p(__typeof__(((type *)0)->field), member_type), \
                 #type "." #field)

PROTO(sqlite3_libversion_number, int (*)(void));
PROTO(sqlite3_threadsafe, int (*)(void));
PROTO(sqlite3_keyword_count, int (*)(void));
PROTO(sqlite3_global_recover, int (*)(void));
PROTO(pthreadMutexInit, int (*)(void));
PROTO(pthreadMutexEnd, int (*)(void));
PROTO(noopMutexInit, int (*)(void));
PROTO(noopMutexEnd, int (*)(void));
PROTO(sqlite3MemRoundup, int (*)(int));
PROTO(sqlite3_str_length, int (*)(sqlite3_str *));
PROTO(sqlite3_backup_remaining, int (*)(sqlite3_backup *));
PROTO(sqlite3_backup_pagecount, int (*)(sqlite3_backup *));
PROTO(sqlite3_vtab_distinct, int (*)(sqlite3_index_info *));
PROTO(pcache1Pagecount, int (*)(sqlite3_pcache *));
PROTO(nolockCheckReservedLock, int (*)(sqlite3_file *, int *));
PROTO(memdbAccess, int (*)(sqlite3_vfs *, const char *, int, int *));
PROTO(memjrnlFileSize, int (*)(sqlite3_file *, sqlite_int64 *));
PROTO(pthreadMutexEnter, void (*)(sqlite3_mutex *));
PROTO(pthreadMutexLeave, void (*)(sqlite3_mutex *));
PROTO(pthread_mutex_lock, int (*)(pthread_mutex_t *));
PROTO(pthread_mutex_unlock, int (*)(pthread_mutex_t *));

EXTENT(int, 4, 4);
EXTENT(unsigned int, 4, 4);
EXTENT(u32, 4, 4);
EXTENT(Pgno, 4, 4);
EXTENT(sqlite_int64, 8, 8);
EXTENT(sqlite3_int64, 8, 8);
EXTENT(FileChunk *, 8, 8);
EXTENT(sqlite3_str, 32, 8);
FIELD(sqlite3_str, nChar, 24, u32);
EXTENT(sqlite3_backup, 80, 8);
FIELD(sqlite3_backup, nRemaining, 60, Pgno);
FIELD(sqlite3_backup, nPagecount, 64, Pgno);
EXTENT(PCache1, 88, 8);
FIELD(PCache1, nPage, 56, unsigned int);
EXTENT(sqlite3_index_info, 96, 8);
EXTENT(HiddenIndexInfo, 32, 8);
FIELD(HiddenIndexInfo, eDistinct, 112 - sizeof(sqlite3_index_info), int);
EXTENT(sqlite3_file, 8, 8);
EXTENT(MemJournal, 80, 8);
EXTENT(FilePoint, 16, 8);
EXTENT(FileChunk, 16, 8);
FIELD(MemJournal, pFirst, 16, FileChunk *);
FIELD(MemJournal, endpoint, 24, FilePoint);
FIELD(FilePoint, iOffset, 0, sqlite3_int64);
FIELD(FilePoint, pChunk, 8, FileChunk *);
FIELD(FileChunk, pNext, 0, FileChunk *);
EXTENT(sqlite3_mutex, 40, 8);
EXTENT(pthread_mutex_t, 40, 8);
FIELD(sqlite3_mutex, mutex, 0, pthread_mutex_t);
