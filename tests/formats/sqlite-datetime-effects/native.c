/* Controlled observations of SQLite's clock cache and localtime dispatch. */
#include "sqlite3.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { REENTRANT = 1, STATIC_BUFFER, OMITTED };
static const char source_id[] =
    "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76";
static char calls[32];
static sqlite3_int64 seconds[32];
static size_t count;
static int alternate_count;
static int fail_on_alternate;
static int fail_legacy;
static sqlite3_int64 clock_reading = -1;
static const char *running_case;

static void require(int condition, const char *detail) {
    if (!condition) {
        fprintf(stderr, "%s: %s\n", running_case, detail);
        exit(1);
    }
}

static void record(char call, sqlite3_int64 second) {
    require(count + 1 < sizeof(calls), "trace overflow");
    calls[count] = call;
    seconds[count++] = second;
    calls[count] = '\0';
}

struct tm *__wrap_localtime_r(const time_t *clock, struct tm *result) {
    record('R', *clock);
    return gmtime_r(clock, result);
}

struct tm *__wrap_localtime(const time_t *clock) {
    record('S', *clock);
    /* The alternate is consulted even when the first call failed. */
    return NULL;
}

static int alternate(const void *input, void *output) {
    const time_t second = *(const time_t *)input;
    const time_t shifted = second + ((second / 86400) % 2 ? 1800 : -1800);
    record('A', second);
    ++alternate_count;
    if (alternate_count == fail_on_alternate) return 1;
    return gmtime_r(&shifted, output) == NULL;
}

static int clock64(sqlite3_vfs *vfs, sqlite3_int64 *out) {
    (void)vfs;
    record('I', 0);
    *out = clock_reading;
    return SQLITE_OK;
}

static int legacy(sqlite3_vfs *vfs, double *out) {
    (void)vfs;
    record('L', 0);
    *out = 2440587.5 + 1123.75 / 86400000.0;
    if (fail_legacy) {
        fail_legacy = 0;
        return SQLITE_IOERR;
    }
    return SQLITE_OK;
}

static sqlite3 *open_clock(sqlite3_vfs *vfs) {
    sqlite3 *db = NULL;
    require(sqlite3_vfs_register(vfs, 0) == SQLITE_OK, "register VFS");
    require(sqlite3_open_v2(":memory:", &db, SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE,
                            vfs->zName) == SQLITE_OK, "open");
    return db;
}

static void close_clock(sqlite3 *db, sqlite3_vfs *vfs) {
    require(sqlite3_close(db) == SQLITE_OK, "close");
    require(sqlite3_vfs_unregister(vfs) == SQLITE_OK, "unregister VFS");
}

static void query(sqlite3 *db, const char *sql, int code, size_t columns,
                  const char *const *text, const char *trace,
                  const sqlite3_int64 *expected_seconds) {
    running_case = sql;
    sqlite3_stmt *stmt = NULL;
    count = 0;
    alternate_count = 0;
    calls[0] = '\0';
    require(sqlite3_prepare_v2(db, sql, -1, &stmt, NULL) == SQLITE_OK, "prepare");
    const int step_code = sqlite3_step(stmt);
    require(step_code == code, sqlite3_errmsg(db));
    if (code == SQLITE_ROW) {
        require((size_t)sqlite3_column_count(stmt) == columns, "column count");
        for (size_t i = 0; i < columns; ++i) {
            const int type = sqlite3_column_type(stmt, (int)i);
            if (text[i] == NULL) {
                require(type == SQLITE_NULL, "expected SQL NULL");
            } else {
                require(type == SQLITE_TEXT, "expected TEXT");
                const unsigned char *value = sqlite3_column_text(stmt, (int)i);
                require(value && strcmp((const char *)value, text[i]) == 0, "text value");
            }
        }
    } else if (code == SQLITE_ERROR) {
        require(strcmp(sqlite3_errmsg(db), "local time unavailable") == 0, "SQL error message");
    } else if (code == SQLITE_TOOBIG) {
        require(strcmp(sqlite3_errmsg(db), "string or blob too big") == 0, "SQL error message");
    }
    require(strcmp(calls, trace) == 0, "ordered callback kinds");
    for (size_t i = 0; expected_seconds && i < count; ++i) {
        if (seconds[i] != expected_seconds[i]) {
            fprintf(stderr, "call %zu expected %" PRId64 ", got %" PRId64 "\n",
                    i, (int64_t)expected_seconds[i], (int64_t)seconds[i]);
            require(0, "whole Unix seconds");
        }
    }
    sqlite3_finalize(stmt);
}

static void start_reset_cases(sqlite3 *db) {
    const char *inputs[] = {"0,'-1 day'", "'9999-12-31 23:59:59.999','+0.001 seconds'"};
    const char *units[] = {"day", "month", "year"};
    for (size_t i = 0; i < sizeof(inputs) / sizeof(inputs[0]); ++i) {
        for (size_t j = 0; j < sizeof(units) / sizeof(units[0]); ++j) {
            char sql[256];
            const int length = snprintf(sql, sizeof(sql),
                "SELECT datetime(%s,'start of %s','localtime','subsec'),"
                "datetime(%s,'start of %s')", inputs[i], units[j], inputs[i], units[j]);
            running_case = "start-of reset probe";
            require(length >= 0 && (size_t)length < sizeof(sql), "format SQL");
            query(db, sql, SQLITE_ROW, 2, (const char *[]){"2000-01-01 00:00:00.000", NULL},
                  "R", (sqlite3_int64[]){946684800});
        }
    }
}

static void modifier_recovery_cases(sqlite3 *db) {
    const struct {
        const char *reset;
        const char *ordinary;
        sqlite3_int64 second;
        const char *recovered;
        const char *shifted;
    } cases[] = {
        {"'2000-01-01','+10000 years','+01:00'", "'2000-01-01','+01:00'", 946688400,
         "2000-01-01 01:00:00.000", "2000-01-01 01:00:01.000"},
        {"'2000-01-01','+10000 years','+0001-00-00'", "'2000-01-01','+0001-00-00'", 978307200,
         "2001-01-01 00:00:00.000", "2001-01-01 00:00:01.000"},
        {"'2000-01-01','+10000 years','+0001-00-00 01:02:03.004'",
         "'2000-01-01','+0001-00-00 01:02:03.004'", 978310923,
         "2001-01-01 01:02:03.004", "2001-01-01 01:02:04.004"},
        {"0,'-1 day','end of day','floor'", "'2000-01-01','end of day','floor'", 946771199,
         "2000-01-01 23:59:59.999", "2000-01-02 00:00:00.999"},
        {"0,'-1 day','end of day','ceiling'", "'2000-01-01','end of day','ceiling'", 946771199,
         "2000-01-01 23:59:59.999", "2000-01-02 00:00:00.999"},
    };
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        char sql[512];
        const int length = snprintf(sql, sizeof(sql),
            "SELECT datetime(%s), datetime(%s,'subsec'), datetime(%s,'localtime','subsec'),"
            "datetime(%s,'localtime','+1 second','utc','subsec')",
            cases[i].reset, cases[i].ordinary, cases[i].reset, cases[i].reset);
        running_case = "modifier recovery probe";
        require(length >= 0 && (size_t)length < sizeof(sql), "format SQL");
        query(db, sql, SQLITE_ROW, 4,
              (const char *[]){NULL, cases[i].recovered, cases[i].recovered, cases[i].shifted},
              "RRR", (sqlite3_int64[]){cases[i].second, cases[i].second, cases[i].second + 1});
    }
}

static void signed_remainder_cases(sqlite3 *db) {
    const struct {
        const char *modifier;
        const char *time;
        const char *datetime;
    } cases[] = {
        {"+00:00:00.001", "00:00:00.''(", "0000-01-01 00:00:00.''("},
        {"+00:00:00.004", "00:00:00.''+", "0000-01-01 00:00:00.''+"},
        {"+00:00:00.999", "00:00:00.000", "0000-01-01 00:00:00.000"},
        {"+00:00", "00:00:00.000", "0000-01-01 00:00:00.000"},
    };
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        char sql[256];
        const int length = snprintf(sql, sizeof(sql),
            "SELECT time(0,'-1 day','%s','localtime','subsec'),"
            "datetime(0,'-1 day','%s','localtime','subsec'),datetime(0,'-1 day','%s')",
            cases[i].modifier, cases[i].modifier, cases[i].modifier);
        running_case = "signed remainder probe";
        require(length >= 0 && (size_t)length < sizeof(sql), "format SQL");
        query(db, sql, SQLITE_ROW, 3, (const char *[]){cases[i].time, cases[i].datetime, NULL},
              "RR", (sqlite3_int64[]){946684800, 946684800});
    }
    query(db, "SELECT datetime(0,'-1 day','+00:00:00.001','localtime'),"
              "strftime('%f|%S|%T|%s',0,'-1 day','+00:00:00.001','localtime','subsec')",
          SQLITE_ROW, 2, (const char *[]){"0000-01-01 00:00:00", "-0.999|00|00:00:00|-62167219200.998"},
          "RR", (sqlite3_int64[]){946684800, 946684800});
}

static void strftime_clock_range(sqlite3 *db) {
    clock_reading = INT64_C(464269060799999);
    query(db, "SELECT strftime('%F %T %f')", SQLITE_ROW, 1,
          (const char *[]){"9999-12-31 23:59:59 59.999"}, "I", NULL);

    static const char omitted[] =
        "SELECT strftime('%d|%e|%f|%F|%G|%g|%H|%k|%I|%l|%j|%J|%m|%M|%p|%P|%R|%s|%S|%T|"
        "%u|%w|%U|%V|%W|%Y|%%'), strftime('%F %T %J %j','now')";
    static const char reset[] =
        "00| 0|00.000|0000-00-00|1999|99|00| 0|12|12|001|2451544.5|00|00|AM|am|"
        "00:00|946684800|00|00:00:00|6|6|00|52|00|0000|%";
    clock_reading = INT64_C(464269060800000);
    query(db, omitted, SQLITE_ROW, 2, (const char *[]){reset, NULL}, "I", NULL);
    clock_reading = INT64_MAX;
    query(db, omitted, SQLITE_ROW, 2, (const char *[]){reset, NULL}, "I", NULL);
    query(db, "SELECT strftime(''),strftime('literal %%'),strftime('%Q%j'),strftime('%j%'),"
              "strftime('%F'||char(0)||'%j')", SQLITE_ROW, 5,
          (const char *[]){"", "literal %", NULL, NULL, "0000-00-00"}, "I", NULL);

    const int old_length = sqlite3_limit(db, SQLITE_LIMIT_LENGTH, 30);
    query(db, "SELECT strftime('%J%J%J%J')", SQLITE_TOOBIG, 0, NULL, "I", NULL);
    query(db, "SELECT strftime('%J%J%J%J%Q')", SQLITE_ROW, 1,
          (const char *[]){NULL}, "I", NULL);
    sqlite3_limit(db, SQLITE_LIMIT_LENGTH, old_length);
}

int main(void) {
    running_case = "profile";
    require(strcmp(sqlite3_sourceid(), source_id) == 0 && sizeof(time_t) == 8 &&
            (time_t)-1 < 0, "source or time_t profile");
    require(sqlite3_compileoption_used("OMIT_LOCALTIME") == (TEST_PROFILE == OMITTED),
            "SQLITE_OMIT_LOCALTIME");
    sqlite3_vfs base = *sqlite3_vfs_find(NULL);
    base.zName = "datetime-effects-clock";
    base.iVersion = 2;
    base.xCurrentTimeInt64 = clock64;
    base.xCurrentTime = legacy;
    sqlite3 *db = open_clock(&base);
    query(db, "SELECT datetime('now'),datetime(),datetime('subsec')",
          SQLITE_ROW, 3, (const char *[]){NULL, NULL, NULL}, "I", NULL);

    if (TEST_PROFILE == REENTRANT) {
        query(db, "SELECT datetime('1970-01-01 00:00:00.123','localtime','subsec')",
              SQLITE_ROW, 1, (const char *[]){"1970-01-01 00:00:00.123"}, "R",
              (sqlite3_int64[]){0});
        query(db, "SELECT datetime('9999-12-31','+1 day','localtime')",
              SQLITE_ROW, 1, (const char *[]){"0000-01-01 00:00:00"}, "R",
              (sqlite3_int64[]){946684800});
        query(db, "SELECT datetime('-0001-01-01','localtime')",
              SQLITE_ROW, 1, (const char *[]){"-0001-01-01 00:00:00"}, "R",
              (sqlite3_int64[]){915148800});
        query(db, "SELECT datetime(0,'-1 day','end of day','localtime','subsec'),"
                  "datetime(0,'-1 day','end of day'),"
                  "datetime(0,'-1 day','end of year','localtime','subsec'),"
                  "datetime(0,'-1 day','end of year'),"
                  "datetime(0,'-1 day','end of month','localtime','subsec'),"
                  "datetime(0,'-1 day','end of month')",
              SQLITE_ROW, 6,
              (const char *[]){"2000-01-01 23:59:59.999", NULL, "2000-01-01 23:59:59.999", NULL,
                              "1999-12-31 23:59:59.999", NULL},
              "RRR", (sqlite3_int64[]){946771199, 946771199, 946684799});
        query(db, "SELECT datetime(0,'-1 day','weekday +1','localtime','subsec'),"
                  "datetime(0,'-1 day','weekday +1'),"
                  "datetime('2000-01-01','+10000 years','+1 day','localtime','subsec'),"
                  "datetime('2000-01-01','+10000 years','+1 day')",
              SQLITE_ROW, 4,
              (const char *[]){"2000-01-03 00:00:00.000", NULL, "2000-01-02 00:00:00.000", NULL},
              "RR", (sqlite3_int64[]){946857600, 946771200});
        query(db, "SELECT datetime('-4713-11-20','weekday 6','localtime','subsec'),"
                  "datetime('-4713-11-20','weekday 6','localtime','+1 second','utc','subsec'),"
                  "datetime('-4713-11-20','weekday 6'),datetime('-4713-11-20','weekday -6'),"
                  "datetime('-4713-11-20','weekday -6','+400 days','localtime','subsec')",
              SQLITE_ROW, 5,
              (const char *[]){"-4713-11-29 00:00:00.000", "-4713-11-29 00:00:01.000",
                              "-4713-11-29 00:00:00", NULL, "-4712-12-26 00:00:00.000"},
              "RRRR", (sqlite3_int64[]){943833600, 943833600, 943833601, 977788800});
        modifier_recovery_cases(db);
        signed_remainder_cases(db);
        start_reset_cases(db);
        query(db, "SELECT timediff('2023-03-01','2023-01-31')",
              SQLITE_ROW, 1, (const char *[]){"+0000-00-29 00:00:00.000"}, "", NULL);
    }
    sqlite3_test_control(SQLITE_TESTCTRL_LOCALTIME_FAULT, 2, alternate);
    if (TEST_PROFILE == OMITTED) {
        query(db, "SELECT datetime('1970-01-01','localtime'),datetime('1970-01-01','utc')",
              SQLITE_ROW, 2, (const char *[]){NULL, NULL}, "", NULL);
    } else {
        const char *trace = TEST_PROFILE == REENTRANT ? "AAAA" : "SASASASA";
        const sqlite3_int64 expected[] = {972778200, 972776400, 972780000, 972776400};
        const sqlite3_int64 doubled[] = {972778200, 972778200, 972776400, 972776400,
                                        972780000, 972780000, 972776400, 972776400};
        const sqlite3_int64 *args = TEST_PROFILE == REENTRANT ? expected : doubled;
        const char *sql = "SELECT datetime('2000-10-29 00:10:00','utc')";
        query(db, sql, SQLITE_ROW, 1, (const char *[]){"2000-10-28 23:40:00"}, trace, args);
        fail_on_alternate = 4;
        query(db, sql, SQLITE_ERROR, 0, NULL, trace, args);
        fail_on_alternate = 0;
    }
    clock_reading = INT64_C(210866760001123);
    const char *pipeline = "SELECT datetime('subsec','localtime','localtime','+1 minute')";
    if (TEST_PROFILE == OMITTED) {
        query(db, pipeline, SQLITE_ROW, 1, (const char *[]){NULL}, "I", NULL);
    } else {
        query(db, pipeline, SQLITE_ROW, 1, (const char *[]){"1969-12-31 23:31:01.123"},
              TEST_PROFILE == REENTRANT ? "IA" : "ISA", (sqlite3_int64[]){0, 1, 1});
    }
    query(db, "SELECT strftime(NULL,'now','localtime')",
          SQLITE_ROW, 1, (const char *[]){NULL}, "", NULL);
    query(db, "SELECT strftime('%Q','subsec')",
          SQLITE_ROW, 1, (const char *[]){NULL}, "I", NULL);
    query(db, "SELECT datetime('now','bad modifier','localtime')",
          SQLITE_ROW, 1, (const char *[]){NULL}, "I", NULL);
    clock_reading = INT64_C(464269060800000);
    query(db, "SELECT datetime(),datetime('now')",
          SQLITE_ROW, 2, (const char *[]){"0000-00-00 00:00:00", NULL}, "I", NULL);
    strftime_clock_range(db);
    sqlite3_test_control(SQLITE_TESTCTRL_LOCALTIME_FAULT, 0);
    close_clock(db, &base);

    base.xCurrentTimeInt64 = NULL;
    db = open_clock(&base);
    fail_legacy = 1;
    query(db, "SELECT time('subsec'),time('subsec'),time('subsec')",
          SQLITE_ROW, 3, (const char *[]){NULL, "00:00:01.123", "00:00:01.123"}, "LL", NULL);
    close_clock(db, &base);
    printf("SQLite datetime effects profile %d passed\n", TEST_PROFILE);
    return 0;
}
