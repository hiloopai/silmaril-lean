#!/bin/bash
# sqlite3-only fixture: pinned differential evidence of sqlite3 arithmetic
# behavior. This script tests actual sqlite3, NOT the Lean evaluator.
#
# All expected values were recorded from sqlite3 3.46.1 (libsqlite3-dev).
# The expected behavior for overflow edge cases (§ 6, 8, 9, 14, 15) is
# REAL promotion, not wrapping. In particular:
#   - minValue / -1 → real (not integer wrap)
#   - -(minValue)   → real (not integer wrap)
#   - minValue * -1 → real
#
# The Lean arithmetic core models these cases; this fixture provides the
# ground-truth oracle for correctness of that model.
#
# Usage: bash tests/sqlite/arith-oracle.sh [path-to-sqlite3-cli]
#
# The CLI must accept: <sqlite3-cli> "SQL" and print column=value lines.
# Default: build a minimal CLI from libsqlite3-dev.

set -euo pipefail

SQLITE="${1:-}"

if [ -z "$SQLITE" ]; then
  # Build a minimal sqlite3 CLI from libsqlite3-dev
  TMP="$(mktemp -d)"
  cat > "$TMP/sqlite3_cli.c" << 'CEOF'
#include <sqlite3.h>
#include <stdio.h>
#include <string.h>

static int callback(void *data, int argc, char **argv, char **azColName) {
    for (int i = 0; i < argc; i++)
        printf("%s=%s\n", azColName[i], argv[i] ? argv[i] : "NULL");
    return 0;
}

int main(int argc, char **argv) {
    sqlite3 *db;
    char *zErrMsg = 0;
    if (argc < 2) return 1;
    if (sqlite3_open(":memory:", &db)) return 1;
    int rc = sqlite3_exec(db, argv[1], callback, 0, &zErrMsg);
    if (rc != SQLITE_OK) { fprintf(stderr, "SQL error: %s\n", zErrMsg); sqlite3_free(zErrMsg); }
    sqlite3_close(db);
    return rc != SQLITE_OK ? 1 : 0;
}
CEOF
  gcc -o "$TMP/sqlite3_cli" "$TMP/sqlite3_cli.c" -lsqlite3
  SQLITE="$TMP/sqlite3_cli"
  trap "rm -rf $TMP" EXIT
fi

pass=0
fail=0

check() {
  local desc="$1" sql="$2" expected="$3"
  actual=$("$SQLITE" "$sql" 2>&1 || true)
  if [ "$actual" = "$expected" ]; then
    echo "PASS: $desc"
    pass=$((pass + 1))
  else
    echo "FAIL: $desc"
    echo "  SQL:      $sql"
    echo "  expected: $expected"
    echo "  actual:   $actual"
    fail=$((fail + 1))
  fi
}

echo "=== SQLite arithmetic oracle tests ==="
echo ""

# § 1. Simple integer arithmetic
check "2 + 3 = 5 (integer)" \
  "SELECT 2 + 3, typeof(2 + 3)" \
  "2 + 3=5
typeof(2 + 3)=integer"

# § 2. Integer overflow → real promotion
check "maxInt + 1 → real" \
  "SELECT typeof(9223372036854775807 + 1)" \
  "typeof(9223372036854775807 + 1)=real"

# § 3. Division by zero → NULL
check "1 / 0 → NULL" \
  "SELECT 1/0, typeof(1/0)" \
  "1/0=NULL
typeof(1/0)=null"

# § 4. Integer division truncation
check "7 / 2 = 3" \
  "SELECT 7/2, typeof(7/2)" \
  "7/2=3
typeof(7/2)=integer"

# § 5. Modulo
check "7 % 2 = 1" \
  "SELECT 7 % 2, typeof(7 % 2)" \
  "7 % 2=1
typeof(7 % 2)=integer"

# § 6. Negation overflow
check "-minInt → real" \
  "SELECT typeof(-(-9223372036854775808))" \
  "typeof(-(-9223372036854775808))=real"

# § 7. NULL propagation
check "NULL + 1 → NULL" \
  "SELECT NULL + 1, typeof(NULL + 1)" \
  "NULL + 1=NULL
typeof(NULL + 1)=null"

# § 8. Multiplication overflow
check "maxInt * 2 → real" \
  "SELECT typeof(9223372036854775807 * 2)" \
  "typeof(9223372036854775807 * 2)=real"

# § 9. Subtraction overflow
check "minInt - 1 → real" \
  "SELECT typeof(-9223372036854775808 - 1)" \
  "typeof(-9223372036854775808 - 1)=real"

# § 10. Non-overflow subtraction
check "10 - 3 = 7" \
  "SELECT 10 - 3, typeof(10 - 3)" \
  "10 - 3=7
typeof(10 - 3)=integer"

# § 11. Write-position check: INSERT with arithmetic expression
check "INSERT VALUES with arithmetic" \
  "CREATE TABLE t(x INTEGER); INSERT INTO t VALUES(2 + 3); SELECT x, typeof(x) FROM t;" \
  "x=5
typeof(x)=integer"

# § 12. Negative integer division (C99/SQLite truncation toward zero)
check "-7 / 2 = -3 (toward zero)" \
  "SELECT (-7)/2, typeof((-7)/2)" \
  "(-7)/2=-3
typeof((-7)/2)=integer"

# § 13. Negative remainder (sign follows dividend, C99/SQLite)
check "-7 % 3 = -1" \
  "SELECT (-7) % 3, typeof((-7) % 3)" \
  "(-7) % 3=-1
typeof((-7) % 3)=integer"

# § 14. minValue / -1 → real (NOT wrapping!)
# SQLite promotes this to real, same as other overflow cases.
# A checked model that wraps minValue/-1 is incorrect.
check "minValue / -1 → real" \
  "SELECT typeof((-9223372036854775808) / (-1))" \
  "typeof((-9223372036854775808) / (-1))=real"

# § 15. minValue * -1 → real
check "minValue * -1 → real" \
  "SELECT typeof((-9223372036854775808) * (-1))" \
  "typeof((-9223372036854775808) * (-1))=real"

echo ""
echo "=== Results: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
