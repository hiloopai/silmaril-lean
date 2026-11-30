#!/usr/bin/env python3
"""Compare the Lean stages with bound SQLite 3.54.1 calls and decimal conversion."""
import ctypes as C
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
UPSTREAM = ROOT / "corpus/sqlite/upstream/sqlite-amalgamation-3540100"
SOURCE = b"2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
LIMIT_LENGTH = 0
LIMIT_FUNCTION_ARG = 6


def real_bits(value):
    return struct.unpack("<Q", struct.pack("<d", value))[0]


def sql_real(bits):
    return struct.unpack("<d", struct.pack("<Q", bits))[0]


def arg(value):
    if value is None:
        return {"tag": "null"}
    if isinstance(value, int):
        return {"tag": "int", "integer": value}
    if isinstance(value, float):
        return {"tag": "real", "bits": real_bits(value)}
    if isinstance(value, str):
        return {"tag": "text", "bytes": list(value.encode())}
    if isinstance(value, bytes):
        return {"tag": "blob", "bytes": list(value)}
    return value


def call(op, *args, **limits):
    defaults = dict(bytes=[], integer=0, bits=0)
    return dict(op=op, args=[defaults | arg(a) for a in args], fnLimit=1000, length=1000000000) | limits


class Oracle:
    def __init__(self, library):
        self.lib = C.CDLL(library)
        ptr, cstr, i, i64, u64, dbl = C.c_void_p, C.c_char_p, C.c_int, C.c_int64, C.c_uint64, C.c_double
        address = C.POINTER(ptr)
        signatures = {
            "sqlite3_sourceid": (cstr,),
            "sqlite3_open": (i, cstr, address),
            "sqlite3_close": (i, ptr),
            "sqlite3_prepare_v2": (i, ptr, cstr, i, address, ptr),
            "sqlite3_limit": (i, ptr, i, i),
            "sqlite3_errmsg": (cstr, ptr),
            "sqlite3_finalize": (i, ptr),
            "sqlite3_step": (i, ptr),
            "sqlite3_bind_null": (i, ptr, i),
            "sqlite3_bind_int64": (i, ptr, i, i64),
            "sqlite3_bind_double": (i, ptr, i, dbl),
            "sqlite3_bind_blob64": (i, ptr, i, cstr, u64, ptr),
            "sqlite3_bind_text64": (i, ptr, i, cstr, u64, ptr, C.c_uint8),
            "sqlite3_column_type": (i, ptr, i),
            "sqlite3_column_int64": (i64, ptr, i),
            "sqlite3_column_double": (dbl, ptr, i),
            "sqlite3_column_text": (ptr, ptr, i),
            "sqlite3_column_bytes": (i, ptr, i),
            "silmaril_datetime_atof": (i, cstr, C.POINTER(u64)),
        }
        for name, (result, *inputs) in signatures.items():
            function = getattr(self.lib, name)
            function.restype = result
            function.argtypes = inputs
        assert self.lib.sqlite3_sourceid() == SOURCE
        self.db = ptr()
        assert self.lib.sqlite3_open(b":memory:", C.byref(self.db)) == 0

    def close(self):
        assert self.lib.sqlite3_close(self.db) == 0

    def bind(self, stmt, index, a):
        lib = self.lib
        tag = a["tag"]
        if tag == "null":
            rc = lib.sqlite3_bind_null(stmt, index)
        elif tag == "int":
            rc = lib.sqlite3_bind_int64(stmt, index, a["integer"])
        elif tag == "real":
            rc = lib.sqlite3_bind_double(stmt, index, sql_real(a["bits"]))
        else:
            data = bytes(a["bytes"])
            if tag == "blob":
                rc = lib.sqlite3_bind_blob64(stmt, index, data, len(data), -1)
            else:
                enc = {"text": 1, "utf16le": 2, "utf16be": 3}[tag]
                rc = lib.sqlite3_bind_text64(stmt, index, data, len(data), -1, enc)
        assert rc == 0, (index, a, rc)

    def evaluate(self, case):
        lib = self.lib
        op, args = case["op"], case["args"]
        if op == "atof":
            bits = C.c_uint64()
            if lib.silmaril_datetime_atof(bytes(args[0]["bytes"]), C.byref(bits)):
                return ["real", bits.value]
            return ["null"]
        if op == "stringify":
            sql = "SELECT CAST(? AS TEXT)"
        else:
            sql = f"SELECT {op}({','.join('?' for _ in args)})"
        stmt = C.c_void_p()
        lib.sqlite3_limit(self.db, LIMIT_LENGTH, 1000000000)
        lib.sqlite3_limit(self.db, LIMIT_FUNCTION_ARG, case.get("fnLimit", 1000))
        rc = lib.sqlite3_prepare_v2(self.db, sql.encode(), -1, C.byref(stmt), None)
        if rc:
            message = lib.sqlite3_errmsg(self.db)
            if rc == 1 and message.startswith(b"wrong number of arguments"):
                return ["prepare", "wrongArity"]
            if rc == 1 and message.startswith(b"too many arguments"):
                return ["prepare", "tooManyArguments"]
            raise RuntimeError((sql, rc, message))
        try:
            for index, value in enumerate(args, 1):
                self.bind(stmt, index, value)
            lib.sqlite3_limit(self.db, LIMIT_LENGTH, case.get("length", 1000000000))
            rc = lib.sqlite3_step(stmt)
            if rc != 100:
                return ["step", rc, lib.sqlite3_errmsg(self.db).decode()]
            tag = lib.sqlite3_column_type(stmt, 0)
            if tag == 5:
                return ["null"]
            if tag == 1:
                return ["int", lib.sqlite3_column_int64(stmt, 0)]
            if tag == 2:
                return ["real", real_bits(lib.sqlite3_column_double(stmt, 0))]
            assert tag == 3, tag
            address = lib.sqlite3_column_text(stmt, 0)
            return ["text", list(C.string_at(address, lib.sqlite3_column_bytes(stmt, 0)))]
        finally:
            lib.sqlite3_finalize(stmt)


def verify_source():
    manifest = ROOT / "corpus/sqlite/upstream.sha256"
    expected = dict((Path(name).name, digest) for digest, name in
                    (line.split() for line in manifest.read_text().splitlines() if line.strip()))
    for name in ("sqlite3.c", "sqlite3.h"):
        actual = hashlib.sha256((UPSTREAM / name).read_bytes()).hexdigest()
        if actual != expected[name]:
            raise RuntimeError(f"unexpected SHA-256 for {name}: {actual}")


def run(cases, lake):
    verify_source()
    with tempfile.TemporaryDirectory(prefix="sqlite-datetime-pure-") as tmp:
        library = Path(tmp) / "sqlite.so"
        subprocess.run([
            os.environ.get("CC", "gcc"), "-std=gnu11", "-O2", "-ffp-contract=off",
            "-fno-fast-math", "-DHAVE_LOCALTIME_R=1", "-DSQLITE_THREADSAFE=1",
            "-DSQLITE_OMIT_LOAD_EXTENSION=1", "-fPIC", "-shared", "-I", UPSTREAM,
            HERE / "native.c", "-lm", "-pthread", "-o", library,
        ], check=True)
        oracle = Oracle(str(library))
        try:
            expected = [oracle.evaluate(case) for case in cases]
            replays = []
            replay_values = []
            for case, difference in zip(cases, expected, strict=True):
                if case["op"] != "timediff" or difference[0] != "text":
                    continue
                target, source = case["args"]
                replay = call("julianday", source, bytes(difference[1]))
                want = oracle.evaluate(call("julianday", target))
                if oracle.evaluate(replay) != want:
                    raise RuntimeError(f"native timediff replay disagrees for {case}")
                replays.append(replay)
                replay_values.append(want)
            expected += replay_values
            cases += replays
        finally:
            oracle.close()
        stdin = "".join(json.dumps(case) + "\n" for case in cases)
        lean = subprocess.run([
            lake, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
            "--run", HERE / "Observe.lean",
        ], cwd=ROOT, input=stdin, text=True, stdout=subprocess.PIPE)
        if lean.returncode:
            sys.stderr.write(lean.stdout)
            lean.check_returncode()
    actual = [json.loads(line) for line in lean.stdout.splitlines()]
    mismatches = [(case, want, got) for case, want, got in zip(cases, expected, actual, strict=True)
                  if want != got]
    for case, want, got in mismatches[:30]:
        print(json.dumps(case), f"\n  SQLite {want}\n  Lean   {got}")
    if mismatches:
        raise SystemExit(f"{len(mismatches)} / {len(cases)} differential observations differ")
    print(f"{len(cases)} SQLite 3.54.1 differential observations match "
          f"({len(replays)} timediff reapplications)")


def cases():
    # C-string scanner, calendar cache, civil forms and the lower tail.
    civil = [
        "1970-01-01", "1970-01-01 00:00", "1970-01-01 00:00:00",
        "1970-01-01 00:00:00.001", "1970-01-01T00:00",
        "1970-01-01T00:00:00", "1970-01-01T00:00:00.0005", "00:00", "00:00:00",
        "00:00:00.0004999999999999999", "00:00:00.1236", "00:00:59.9999",
        "24:00", "24:00:00.0001", "2023-02-31", "-0001-12-31 24:00",
        "2023-02-31 24:00", "9999-12-31 24:00", "-4713-11-24 11:59-00:01",
        "-4713-11-24 11:59:59.999", "0000-02-29", "1900-02-29", "2000-02-29",
        "1582-10-05", "2021-01-01TT \t03:04:05z", "2021-01-01t03:04",
        "2021-01-0103:04", "2021-01-01T T\r", "2021-01-01 03:04-14:59",
        "03:04+14:59", "03:04+15:00", "03:04+00:00z", "12:00:60", "12:00:00.",
        " 2000-01-01", "2000-01-01\0extra", b"2000-01-01", b"\xff2000-01-01",
        "00:00:00." + "9" * 200, "00:00:00." + "0" * 310, None,
    ]
    for value, fn in itertools.product(civil, ("date", "time", "datetime", "julianday", "unixepoch")):
        yield call(fn, value)
        yield call(fn, value, "subsec")

    # A long fractional cache can be discarded without executing the undefined cast.
    extreme_fraction = "00:00:00." + "9" * 310
    yield call("time", extreme_fraction, "start of day")
    yield call("datetime", extreme_fraction, "end of month", "subsec")
    yield call("time", extreme_fraction, None)
    yield call("time", "24:00:00." + "9" * 310)

    # Numeric input, signed zero, cuts and C-to-SQL storage observations.
    values = [
        0, -0.0, -1, -(2**63), 2**63 - 1, 2451544.5, " +.5e-2\t", " +.5e-\t",
        b"2.4515445e6\0invalid", "1e999", "-1e999", 5e-324, math.inf, -math.inf, math.nan,
    ]
    for cut in (0., 5373484.5, -210866760000., 253402300799., 253402300800., 2440587.5,
                .0005 / 86400, .0005, -.0005):
        values.extend((math.nextafter(cut, -math.inf), cut, math.nextafter(cut, math.inf)))
    for value, mode in itertools.product(values, ([], ["auto"], ["unixepoch"], ["julianday"])):
        yield call("julianday", value, *mode)
        yield call("unixepoch", value, *mode, "subsecond")

    for value in ("2023-02-31", "2024-01-31 01:02:03.1236", "2024-03-01 12:34:56Z",
                  0, "9999-12-31 23:59:59.999", "04:00+03:00"):
        modifiers = [
            "auto", "julianday", "unixepoch", "24:00", "-00:00:00.001", "+01:02",
            "-01:02:03", "+01:02:03.456", "+01:00-03:00", "00:00+01:00", "+00:00Z",
            "+0001-02-03", "-0001-02-03 01:02", "+0001-02-03 01:02:03",
            "-00001-02-03\t01:02:03.004", "+14712-00-00", "+14713-00-00", "+0001-02-03 24:00:00",
            "+0000-12-00", "+0000-00-31", "+0001-01-00  01:00",
            "1 days ", " 1 days", ".5 days", "+.5 DAYS", "-1.5 month", "+1.5 YEARS",
            "4e-4 second", "-5e-4 seconds", "2.25 MINUTES", "-1 HOUR", "+2 days",
            "ceiling", "floor", "start of day", "start of month", "start of year",
            "start of week", "end of day", "end of month", "end of year", "end  of day",
            "weekday -0", "weekday 2e-0", "weekday 0.5", "weekday -7", "WeEkDaY +6",
            "SUBSECOND", b"floor\0bad", 1, 1.0, None,
        ]
        for week_day in range(7):
            modifiers.extend((f"weekday {week_day}", f"weekday -{week_day}"))
        for m in modifiers:
            yield call("datetime", value, m, "subsec")

    # These controls exercise the date boundary both with live fields and
    # after the lower/upper iJD check resets them. A wholly invalid state
    # short-circuits before a following localtime.
    for edge, period in itertools.product(("start", "end"), ("day", "month", "year")):
        modifier = f"{edge} of {period}"
        yield call("datetime", "2024-02-17 12:34:56.789", modifier, "subsec")
        yield call("datetime", 0, "-1 day", modifier)
        yield call("datetime", "9999-12-31 23:59:59.999", "+0.001 seconds", modifier)
        yield call("datetime", "2000-01-01", "+10000 years", modifier, "localtime")
    yield call("datetime", "9999-12-01 12:00", "end of month")

    continuations = [
        (0, "-1 day", "weekday +1"),
        ("2000-01-01", "+10000 years", "+1 day"),
        (0, "-1 day", "end of day", "floor"),
        (0, "-1 day", "end of day", "ceiling"),
        ("2000-01-01", "+10000 years", "+01:00"),
        ("2000-01-01", "+10000 years", "+0001-00-00"),
        ("2000-01-01", "+10000 years", "+0001-00-00 01:02:03.004"),
        (-1, "weekday +1"),
        (-1, "+0001-00-00"),
        (-1, "+0001-00-00 01:02:03.004"),
    ]
    for args in continuations:
        yield call("datetime", *args, "subsec")

    # Weekday preserves C's signed remainder for cached dates below the grid.
    # A later day shift can make results visible even when weekday alone gives NULL.
    for date, target, tail in itertools.product(
            ("-4713-01-01", "-4713-11-20", "-4713-11-22", "-4713-11-24", "2024-02-17"),
            ("0", "-0", "5", "6", "-6", "6e-0"), ([], ["+400 days"])):
        yield call("datetime", date, f"weekday {target}", *tail, "subsec")

    ordered = [
        ("+1 month", "floor"), ("+1 month", "floor", "floor"), ("+1 month", "ceiling", "floor"),
        ("floor", "+1 month"), ("+1.5 months", "floor"), ("+1 day", "-1 month"),
        ("-1 month", "+1 day"), ("+0 days", "julianday"), ("subsec", "auto"),
        ("+0 day", "unixepoch"), ("end of day", "start of month"),
        ("start of year", "weekday -6"), ("start of day", "end of month", "floor"),
        ("+176545 months", "-176545 months"), ("-100000 days", "+100000 days"),
        ("+5373484 days", "-5373484 days"), ("+5373485 days", "-5373485 days"),
    ]
    for value, mods in itertools.product((0, "2024-01-31", "2024-02-29", "9999-12-31"), ordered):
        yield call("datetime", value, *mods, "subsec")
    yield call("date", "2000-01-01", *(
        ["400000000000000 seconds"] * 20 + ["-400000000000000 seconds"] * 20))
    for unit, limit in (("second", 464269992787968.), ("minute", 7737900007424.),
                        ("hour", 128969998336.), ("day", 5373485.),
                        ("month", 176546.), ("year", 14713.)):
        for sign in (-1, 1):
            for amount in (math.nextafter(limit, -math.inf), limit, math.nextafter(limit, math.inf)):
                forward = f"{sign * amount:.17g} {unit}"
                backward = f"{-sign * amount:.17g} {unit}"
                yield call("datetime", "2000-01-01", forward, backward)

    formats = (
        "%d|%e|%f|%F|%G|%g|%H|%I|%j|%J|%k|%l|%m|%M|%p|%P|%R|%s|%S|%T|%U|%u|%V|%w|%W|%Y|%%",
        "%", "%A", "%Y%Q", "", b"%Y\x00%X", b"\x80%Y\xff", "世%Y界", None,
        2**63 - 1, -(2**63), 123.0, -0.0, math.inf, 1.2345678901234567,
    )
    for fmt, value in itertools.product(formats, (
        "2021-01-03 03:04:05.678", "2021-01-04 12:59:59.9999", "2020-12-31 23:59:59",
        "1969-12-31 23:59:59.999", "-0001-01-01", "0000-01-01", "2023-02-31",
        0, 1e-8, 2e-4, "9999-12-31 23:59:59.999", None,
    )):
        yield call("strftime", fmt, value)
        yield call("strftime", fmt, value, "subsec")

    for fmt, limit in itertools.product(
        ("%J", "%f", "%s", "%Y%Y", "aaaa%J", "aaaaa%J", "a" * 17 + "%s", "a" * 27 + "%e%J",
         "%J" * 3, "%Y" * 8, "%J" * 4 + "%Q", "%F" * 4, "%T" * 4, "abcdefgh" * 4, ""),
        (0, 29, 30, 31, 32, 33, 34, 39, 40, 41, 48, 52, 64, 80),
    ):
        yield call("strftime", fmt, "2000-01-01 00:00:09.999", "subsec", length=limit)
    for limit in (0, 1, 8, 9, 10, 11, 18, 19, 23, 24):
        yield call("date", "2000-01-01", length=limit)
        yield call("datetime", "2000-01-01", "subsec", length=limit)
        yield call("timediff", "2000-01-02", "2000-01-01", length=limit)

    long_date = "1900-01-21 01:06:44.231361-14:59"
    for fmt in ("%Y", "%Q", None):
        yield call("strftime", fmt, long_date, length=30)
        yield call("strftime", fmt, long_date, length=32)
    yield call("strftime", b"%Y\0" + b"x" * 31, None, length=30)

    for enc in ("utf16le", "utf16be"):
        def encoded(s):
            codec = {"utf16le": "utf-16le", "utf16be": "utf-16be"}[enc]
            return dict(tag=enc, bytes=list(s.encode(codec, errors="surrogatepass")))
        yield call("datetime", encoded("1970-01-01\0extra"), encoded("+1 hour"))
        yield call("strftime", encoded("🌒%Y\0%X"), "1970-01-01")
        yield call("strftime", encoded("\ud800Z%Y"), "1970-01-01")
        yield call("strftime", encoded("%Y\udc00"), "1970-01-01")
        yield call("strftime", encoded("%Y") | {"bytes": encoded("%Y")["bytes"] + [1]}, "1970-01-01")
        yield call("strftime", encoded("z" * 19 + "%Y"), "1970-01-01", length=30)
        yield call("strftime", None, encoded("€" * 11), length=30)
    for value in (None, 0, "2023-02-28", "2024-02-29", "2024-03-31 01:02:03.004",
                  "-4713-11-24 12:00", "9999-12-31 23:59:59.999"):
        for other in (None, 0, value, "2000-01-31 11:15:23.025",
                      "2023-02-28 23:59:59.999", "2023-03-01", "9999-12-31 23:59:59.999"):
            yield call("timediff", value, other)
            yield call("timediff", other, value)

    yield call("timediff", "2024-03-01 00:00:00.001", "2023-01-31 23:59:59.999")
    yield call("timediff", "2023-01-31 23:59:59.999", "2024-03-01 00:00:00.001")
    yield call("timediff", "2023-03-01", "2023-01-31")
    for argc in (0, 1, 3):
        yield call("timediff", *([None] * argc))
    yield call("timediff", None, None, None, fnLimit=2)
    yield call("strftime")
    yield call("strftime", None, "now")
    yield call("date", *([None] * 1001))
    yield call("date", *([None] * 1000))
    yield call("date", *([None] * 1001), fnLimit=2000)

    # Exercise both numeric conversion directions independently of date quantization.
    rng = random.Random(35401)
    for value in ("", "1E", "1e+", " +.5\v", "\u00a01", "--1", "1_0", "-0.0",
                  "3500000000000000.2500001", "18446744073709551615", "4.9406564584124654e-324",
                  "2.4703282292062327e-324", "2.4703282292062328e-324", "1.7976931348623159e308",
                  "-1e-999999999999", "1e999999999999", "1.0\0junk"):
        yield call("atof", value)
    for exponent in range(-348, 348):
        whole = str(rng.randrange(1, 2**64))
        yield call("atof", f"{whole[0]}.{whole[1:]}{rng.randrange(10**10):010d}e{exponent}")
    for bits in [0, 1, 2**63, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000,
                 0x0010000000000000, 0x7fefffffffffffff, 0x3ff0000000000000] + [
                     rng.getrandbits(64) for _ in range(600)]:
        yield call("stringify", {"tag": "real", "bits": bits})
    combinations = [
        "auto", "unixepoch", "julianday", "floor", "ceiling", "subsec",
        "start of day", "start of month", "start of year", "end of day", "end of month", "end of year",
        "+1.25 months", "-0.5 years", "-2 days", "+1 hour", "+00:00:00.001", "weekday -0",
        "+0001-02-03 08:09:10.001", "-0001-02-03", "weekday 1e-0",
    ]
    for _ in range(300):
        a = rng.uniform(0, 5373484.499)
        b = rng.uniform(0, 5373484.499)
        yield call("timediff", a, b)
        yield call("strftime", "%J|%f|%s|%G|%V|%U|%W", a, "subsec")
        yield call("julianday", a, f"{rng.uniform(-14712, 14712):.17g} years")
        modifiers = rng.choices(combinations, k=rng.randint(2, 5))
        yield call("datetime", rng.choice((a, 0, "2024-02-31", "24:00+01:00")), *modifiers)


def main():
    lake = os.environ.get("LAKE", "lake")
    subprocess.run([lake, "build", "--wfail", "+Silmaril.Formats.Sqlite.DateTime.Pure.Tests",
                    "+Silmaril.Formats.Sqlite.DateTime.Tests"],
                   cwd=ROOT, check=True)
    run(list(cases()), lake)


if __name__ == "__main__":
    main()
