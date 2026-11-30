/* Fixed-context SQL observations against the pinned SQLite 3.54.1 amalgamation. */
#include "sqlite3.h"

#include <float.h>
#include <inttypes.h>
#include <limits.h>
#include <locale.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static const char source_id[] =
    "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76";
static const sqlite3_int64 epoch = INT64_C(210866760000000);
static int clock_calls;
static int legacy_clock_calls;
static int clock_mode;

static int clock64(sqlite3_vfs *vfs, sqlite3_int64 *out) {
    (void)vfs;
    ++clock_calls;
    *out = epoch + 1000 * clock_calls + 123;
    if (clock_mode == 1 && clock_calls == 1) return SQLITE_IOERR;
    if (clock_mode == 2 && clock_calls == 1) *out = 0;
    return SQLITE_OK;
}

static int clock_double(sqlite3_vfs *vfs, double *out) {
    (void)vfs;
    ++legacy_clock_calls;
    *out = 2440587.5 + 1123.75 / 86400000.0;
    return SQLITE_OK;
}

static int local_script(const void *input, void *output) {
    const time_t t = *(const time_t *)input;
    struct tm *result = output;
    int offset = ((t / 86400) % 2) ? 1800 : -1800;
    time_t shifted = t + offset;
    printf("    localtime(%jd)\n", (intmax_t)t);
    if (t == 959609760) return 1; /* 2000-05-29 14:16:00 UTC */
    return gmtime_r(&shifted, result) == NULL;
}

static void require_ok(int rc, const char *operation) {
    if (rc != SQLITE_OK) {
        fprintf(stderr, "%s: SQLite result %d\n", operation, rc);
        exit(2);
    }
}

static void value(sqlite3_stmt *statement, int column) {
    switch (sqlite3_column_type(statement, column)) {
    case SQLITE_NULL:
        fputs("NULL", stdout);
        break;
    case SQLITE_INTEGER:
        printf("INT:%" PRId64, (int64_t)sqlite3_column_int64(statement, column));
        break;
    case SQLITE_FLOAT: {
        const double number = sqlite3_column_double(statement, column);
        uint64_t bits;
        memcpy(&bits, &number, sizeof(bits));
        printf("REAL:0x%016" PRIx64, bits);
        break;
    }
    case SQLITE_TEXT: {
        const unsigned char *bytes = sqlite3_column_text(statement, column);
        const int length = sqlite3_column_bytes(statement, column);
        fputs("TEXT:\"", stdout);
        for (int i = 0; i < length; ++i) {
            const unsigned char b = bytes[i];
            if (b < 32 || b > 126 || b == '\\' || b == '"') printf("\\x%02x", b);
            else putchar(b);
        }
        putchar('"');
        break;
    }
    default:
        fputs("unexpected BLOB", stdout);
        exit(2);
    }
}

static void query(sqlite3 *db, const char *sql) {
    sqlite3_stmt *statement = NULL;
    printf("%s\n", sql);
    int rc = sqlite3_prepare_v2(db, sql, -1, &statement, NULL);
    if (rc != SQLITE_OK) {
        printf("  prepare error %d: %s\n", rc, sqlite3_errmsg(db));
        return;
    }
    while ((rc = sqlite3_step(statement)) == SQLITE_ROW) {
        for (int i = 0; i < sqlite3_column_count(statement); ++i) {
            fputs(i ? " | " : "  ", stdout);
            value(statement, i);
        }
        putchar('\n');
    }
    if (rc != SQLITE_DONE) printf("  step error %d: %s\n", rc, sqlite3_errmsg(db));
    sqlite3_finalize(statement);
}

int main(void) {
    sqlite3 *db = NULL;
    if (strcmp(sqlite3_sourceid(), source_id) || sqlite3_libversion_number() != 3054001) {
        fprintf(stderr, "unexpected SQLite source ID: %s\n", sqlite3_sourceid());
        return 2;
    }
    if (sizeof(time_t) != 8 || sizeof(int) != 4 || sizeof(long) != 8 ||
        sizeof(double) != 8 || FLT_RADIX != 2 || DBL_MANT_DIG != 53) {
        fputs("the fixture expects LP64, binary64 and 64-bit time_t\n", stderr);
        return 2;
    }
    if (!setlocale(LC_ALL, "C") || setenv("TZ", "UTC0", 1)) return 2;
    tzset();
    sqlite3_vfs oracle = *sqlite3_vfs_find(NULL);
    oracle.zName = "datetime-fixture";
    oracle.xCurrentTime = clock_double;
    oracle.xCurrentTimeInt64 = clock64;
    require_ok(sqlite3_vfs_register(&oracle, 0), "register clock");
    require_ok(sqlite3_open_v2(":memory:", &db, SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE,
                              oracle.zName), "open");
    printf("sqlite=%s source=%s\n", sqlite3_libversion(), sqlite3_sourceid());
    static const char *const cases[] = {
        "SELECT date('2024-02-29'),date('2023-02-31'),date('2023-02-31','subsec'),"
        "date('2023-02-31','floor'),date('2023-02-31','ceiling');",
        "SELECT datetime('2013-10-07T04:23:19.120-04:00','subsec'),"
        "datetime('2013-10-07TT 04:23z'),datetime('2013-10-07t04:23z'),"
        "datetime('12:34:56.1236','subsec'),datetime('12:34:59.9999','subsec');",
        "SELECT datetime('24:00:00'),datetime('24:00:00.001'),datetime('24:01'),"
        "datetime('2024-12-31 24:00'),datetime('9999-12-31 24:00'),"
        "time('24:00:00'),datetime('2024-01-01','+24:00'),"
        "datetime('-0001-12-31 24:00');",
        "SELECT datetime(0),datetime(-0.0),datetime(-1),datetime(-1,'unixepoch'),"
        "datetime(5373484.5),datetime(5373484.499999999),datetime(1e999,'auto'),"
        "datetime(5373484.5,'auto'),date('0000-01-01'),date('-4713-11-24');",
        "SELECT datetime(' 2.4405875e6 '),datetime(x'323434303538372e35'),"
        "date('2000-01-01'||char(0)||'x'),date(NULL),date('2000-01-01',NULL),"
        "date('2000-01-01',1),date('2000-01-01',x'666c6f6f72');",
        "SELECT typeof(julianday('1970-01-01')),julianday('1970-01-01 00:00:00.001'),"
        "strftime('%J','1970-01-01 00:00:00.001'),"
        "CAST(strftime('%J','1970-01-01 00:00:00.001') AS REAL),"
        "unixepoch('1969-12-31 23:59:59.999'),"
        "unixepoch('1969-12-31 23:59:59.999','subsec'),"
        "strftime('%s','1969-12-31 23:59:59.999','subsecond');",
        "SELECT datetime(0,'auto'),datetime(0,'unixepoch'),datetime(0,'julianday'),"
        "datetime(253402300799.5,'auto'),datetime(253402300799.5,'unixepoch','subsec'),"
        "datetime(0,'+0 days','unixepoch'),datetime('2000-01-01','julianday');",
        "SELECT datetime('2024-02-29','+1 year','floor'),datetime('2024-02-29','+1 year'),"
        "datetime('2024-01-31','+1.5 months','floor'),"
        "datetime('2000-01-01','+0001-02-03 01:02:03.004','subsec'),"
        "datetime('2000-01-01','-0001-02-03 01:02:03.004','subsec'),"
        "datetime('2000-01-01','-0.0005 seconds','subsec');",
        "SELECT datetime('2024-02-17 12:34','end of month','subsec'),"
        "datetime('9999-12-31','end of month','subsec'),"
        "datetime('9999-12-31','end of year','subsec'),"
        "datetime('2024-02-17 12:34','start of month'),"
        "date('2026-07-04','weekday -0'),date('2026-07-04','weekday +0'),"
        "date('2026-07-04','weekday 1e-0'),date('2026-07-04','weekday -7'),"
        "time('01:02','SUBSECOND');",
        "SELECT strftime('%d|%e|%f|%F|%G|%g|%H|%I|%j|%J|%k|%l|%m|%M|%p|%P|%R|%s|%S|%T|%U|%u|%V|%w|%W|%Y|%%',"
        "'2021-01-03 03:04:05.678'),strftime('%F','-0001-01-01'),date('-0001-01-01'),"
        "strftime('%Q','2000-01-01'),strftime('%','2000-01-01'),strftime(),"
        "strftime(123,'2000-01-01'),strftime(x'2559002551','2000-01-01'),"
        "strftime(NULL,'2000-01-01');",
        "SELECT timediff('2023-02-15','2023-03-15'),timediff('2023-03-15','2023-04-15'),"
        "timediff(2451544.5,2451544.5),timediff(NULL,2451544.5),"
        "timediff('9999-12-31 23:59:59.999',0),"
        "datetime(0,timediff('9999-12-31 23:59:59.999',0),'subsec');",
        "SELECT timediff('2000-01-01');",
        "SELECT timediff('2000-01-01','2000-01-02','subsec');"
    };
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) query(db, cases[i]);
    puts("scripted xCurrentTimeInt64, repeated within a row and over sqlite3_step calls");
    query(db, "WITH t(x) AS (VALUES(1),(2),(3)) "
              "SELECT x,datetime(),unixepoch('now','subsec'),strftime('%s','subsecond'),"
              "current_timestamp FROM t;");
    printf("  clock calls: %d, legacy calls: %d\n", clock_calls, legacy_clock_calls);
    puts("row-dependent clock arguments across sqlite3_step calls");
    query(db, "WITH t(x) AS (VALUES(1),(2),(3)) "
              "SELECT x,unixepoch('now'||substr(x,2),'subsec'),"
              "strftime('%s','now'||substr(x,2),'subsec') FROM t;");
    printf("  clock calls: %d (cumulative)\n", clock_calls);
    puts("same prepared statement after sqlite3_reset");
    sqlite3_stmt *repeat = NULL;
    require_ok(sqlite3_prepare_v2(db, "SELECT unixepoch('subsec')", -1, &repeat, NULL), "prepare reset test");
    for (int i = 0; i < 2; ++i) {
        if (sqlite3_step(repeat) != SQLITE_ROW) return 2;
        fputs("  ", stdout);
        value(repeat, 0);
        putchar('\n');
        require_ok(sqlite3_reset(repeat), "reset");
    }
    sqlite3_finalize(repeat);
    clock_mode = 1;
    clock_calls = 0;
    puts("first VFS callback fails");
    query(db, "SELECT unixepoch('now','subsec'),unixepoch('now','subsec');");
    clock_mode = 2;
    clock_calls = 0;
    puts("first VFS callback returns zero");
    query(db, "SELECT unixepoch('now','subsec'),unixepoch('now','subsec');");
    clock_mode = 0;
    query(db, "SELECT timediff('now','now'),timediff('subsec','now');");
    query(db, "CREATE TABLE pure_check(x CHECK (date(x) IS NOT NULL));");
    query(db, "INSERT INTO pure_check VALUES('now');");

    sqlite3_test_control(SQLITE_TESTCTRL_LOCALTIME_FAULT, 2, local_script);
    query(db, "SELECT datetime('2000-10-29 00:10:00','utc'),"
              "datetime('2022-02-11 00:15:00','utc');");
    query(db, "SELECT datetime('1800-10-29 12:00:00.123','localtime','localtime','subsec'),"
              "datetime('3000-10-30 12:00:00','localtime'),"
              "datetime('2000-10-29 12:00:00-00:00','utc'),"
              "datetime('2000-10-29 12:30:00','subsec','utc');");
    query(db, "SELECT datetime('2000-05-29 14:16:00','localtime');");
    query(db, "SELECT datetime('2000-05-29 14:16:00','utc');");
    query(db, "SELECT datetime('1969-12-31 23:59:59.999','localtime'),"
              "datetime('1970-01-01','localtime'),"
              "datetime('2038-01-18 00:00:00','localtime'),"
              "datetime('2038-01-18 00:00:00.001','localtime');");
    sqlite3_test_control(SQLITE_TESTCTRL_LOCALTIME_FAULT, 0);

    require_ok(sqlite3_close(db), "close");
    require_ok(sqlite3_vfs_unregister(&oracle), "unregister clock");
    oracle.iVersion = 1;
    require_ok(sqlite3_vfs_register(&oracle, 0), "register v1 clock");
    require_ok(sqlite3_open_v2(":memory:", &db, SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE,
                              oracle.zName), "open v1");
    puts("v1 xCurrentTime fallback, Julian REAL to iJD");
    query(db, "SELECT unixepoch('subsec'),strftime('%s','now','subsec');");
    printf("  legacy calls: %d\n", legacy_clock_calls);
    require_ok(sqlite3_close(db), "close v1");
    require_ok(sqlite3_vfs_unregister(&oracle), "unregister v1");
}
