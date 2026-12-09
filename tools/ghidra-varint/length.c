/* Public-domain excerpt from SQLite 3.50.4, sqlite3.c lines 36946–36950.
** https://www.sqlite.org/2025/sqlite-amalgamation-3500400.zip
** https://www.sqlite.org/copyright.html
** These declarations match the amalgamation on x86-64 Linux.
*/
#include <assert.h>
#define SQLITE_PRIVATE static
typedef unsigned long long int u64;

SQLITE_PRIVATE int sqlite3VarintLen(u64 v){
  int i;
  for(i=1; (v >>= 7)!=0; i++){ assert( i<10 ); }
  return i;
}
