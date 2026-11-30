#!/usr/bin/env python3
"""Build pinned SQLite spatial profiles and emit checked JSON observations."""

import argparse
from contextlib import closing
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import shlex
import subprocess
import tempfile
import urllib.request
from zipfile import ZipFile

from cases import check, check_geopoly, check_registration, check_rtrees

ARCHIVE = "sqlite-amalgamation-3540100"
RELEASE = f"https://sqlite.org/2026/{ARCHIVE}.zip"
ARCHIVE_SHA256 = "0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9"
ARCHIVE_SHA3_256 = "92281c86e2957f9b9305890f9ac04204caa7b677cc868dc326d942689df28e30"
AMALGAMATION_SHA256 = "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52"
# Published in the SQLite 3.54.1 release notes.
AMALGAMATION_SHA3_256 = "e2b869d3003b33c942b7dd7063604fbc53553e1b66609570df39b9b7b558ee81"
SOURCE_ID = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
VERSION = "3.54.1"

RTREE = "ENABLE_RTREE"
GEOPOLY = "ENABLE_GEOPOLY"
INT_ONLY = "RTREE_INT_ONLY"
PROFILES = {
    "baseline": (),
    "rtree": (RTREE,),
    "rtree-geopoly": (RTREE, GEOPOLY),
    "rtree-int-only": (RTREE, INT_ONLY),
    "geopoly-alone": (GEOPOLY,),
    "geopoly-int-only-without-rtree": (GEOPOLY, INT_ONLY),
    "rtree-geopoly-int-only": (RTREE, GEOPOLY, INT_ONLY),
}
CFLAGS = ["-std=gnu11", "-O2", "-ffp-contract=off", "-fPIC", "-shared"]
LDLIBS = ["-lm", "-ldl", "-pthread"]

PTR = ctypes.c_void_p
TEXT = ctypes.c_char_p
INT = ctypes.c_int
INT64 = ctypes.c_int64
DOUBLE = ctypes.c_double
SQLITE_OK, SQLITE_ROW, SQLITE_DONE = 0, 100, 101
SQLITE_INTEGER, SQLITE_FLOAT, SQLITE_TEXT, SQLITE_NULL = 1, 2, 3, 5


class Native:
    """Use SQLite's C API directly on the freshly compiled library."""

    def __init__(self, library):
        lib = ctypes.CDLL(str(library))
        signatures = {
            "open": (INT, TEXT, ctypes.POINTER(PTR)),
            "close": (INT, PTR),
            "errmsg": (TEXT, PTR),
            "sourceid": (TEXT,),
            "libversion": (TEXT,),
            "prepare_v2": (INT, PTR, TEXT, INT, ctypes.POINTER(PTR), ctypes.POINTER(TEXT)),
            "bind_parameter_count": (INT, PTR),
            "bind_null": (INT, PTR, INT),
            "bind_int64": (INT, PTR, INT, INT64),
            "bind_double": (INT, PTR, INT, DOUBLE),
            "bind_text": (INT, PTR, INT, TEXT, INT, PTR),
            "step": (INT, PTR),
            "finalize": (INT, PTR),
            "column_count": (INT, PTR),
            "column_type": (INT, PTR, INT),
            "column_int64": (INT64, PTR, INT),
            "column_double": (DOUBLE, PTR, INT),
            "column_text": (TEXT, PTR, INT),
        }
        self.api = {}
        for name, (result, *args) in signatures.items():
            function = getattr(lib, f"sqlite3_{name}")
            function.argtypes = args
            function.restype = result
            self.api[name] = function
        self.db = PTR()
        rc = self.api["open"](b":memory:", ctypes.byref(self.db))
        if rc != SQLITE_OK:
            message = self.error(rc, "open :memory:")
            self.api["close"](self.db)
            raise message

    def error(self, rc, sql):
        message = self.api["errmsg"](self.db).decode()
        return RuntimeError(f"{sql}: SQLite {rc}: {message}")

    def close(self):
        rc = self.api["close"](self.db)
        if rc != SQLITE_OK:
            raise self.error(rc, "close :memory:")

    def rows(self, sql, params=()):
        api = self.api
        stmt = PTR()
        rc = api["prepare_v2"](self.db, sql.encode(), -1, ctypes.byref(stmt), None)
        if rc != SQLITE_OK:
            raise self.error(rc, sql)
        try:
            if api["bind_parameter_count"](stmt) != len(params):
                raise ValueError(f"{sql}: wrong parameter count")
            for i, value in enumerate(params, 1):
                if value is None:
                    rc = api["bind_null"](stmt, i)
                elif isinstance(value, int):
                    rc = api["bind_int64"](stmt, i, value)
                elif isinstance(value, float):
                    rc = api["bind_double"](stmt, i, value)
                elif isinstance(value, str):
                    # SQLITE_TRANSIENT asks SQLite to copy the UTF-8 bytes.
                    rc = api["bind_text"](stmt, i, value.encode(), -1, PTR(-1))
                else:
                    raise TypeError(f"unsupported fixture parameter {value!r}")
                if rc != SQLITE_OK:
                    raise self.error(rc, sql)
            rows = []
            rc = api["step"](stmt)
            while rc == SQLITE_ROW:
                rows.append([self.column(stmt, i) for i in range(api["column_count"](stmt))])
                rc = api["step"](stmt)
            if rc != SQLITE_DONE:
                raise self.error(rc, sql)
            return rows
        finally:
            api["finalize"](stmt)

    def column(self, stmt, i):
        kind = self.api["column_type"](stmt, i)
        if kind == SQLITE_INTEGER:
            return self.api["column_int64"](stmt, i)
        if kind == SQLITE_FLOAT:
            return self.api["column_double"](stmt, i)
        if kind == SQLITE_TEXT:
            return self.api["column_text"](stmt, i).decode()
        if kind == SQLITE_NULL:
            return None
        raise TypeError(f"unexpected SQLite result type {kind}")


def verify_hash(path, expected, algorithm="sha256"):
    actual = hashlib.new(algorithm, path.read_bytes()).hexdigest()
    if actual != expected:
        raise RuntimeError(f"{path.name}: expected {algorithm} {expected}, got {actual}")


def prepare(work, archive):
    if archive is None:
        archive = work / f"{ARCHIVE}.zip"
        with urllib.request.urlopen(RELEASE, timeout=60) as response:
            archive.write_bytes(response.read())
    verify_hash(archive, ARCHIVE_SHA256)
    verify_hash(archive, ARCHIVE_SHA3_256, "sha3_256")
    source = work / "sqlite3.c"
    with ZipFile(archive) as release:
        source.write_bytes(release.read(f"{ARCHIVE}/sqlite3.c"))
    verify_hash(source, AMALGAMATION_SHA256)
    verify_hash(source, AMALGAMATION_SHA3_256, "sha3_256")
    return source


def run_profile(work, cc, source, name, options):
    library = work / f"{name}.so"
    defines = [f"-DSQLITE_{option}=1" for option in options]
    subprocess.run([*cc, *CFLAGS, *defines, str(source), "-o", str(library), *LDLIBS], check=True)
    with closing(Native(library)) as db:
        check("SQLite C identity", [db.api["libversion"]().decode(), db.api["sourceid"]().decode()],
              [VERSION, SOURCE_ID])
        check("SQLite SQL identity", db.rows("SELECT sqlite_version(), sqlite_source_id()"),
              [[VERSION, SOURCE_ID]])
        rtree = RTREE in options
        geopoly = rtree and GEOPOLY in options
        int_only = INT_ONLY in options
        result = {"defines": defines, "registration": check_registration(db, options, rtree, geopoly)}
        if rtree:
            result["rtree"] = check_rtrees(db, int_only)
        if geopoly:
            result["geopoly"] = check_geopoly(db, int_only)
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="use a local copy of the pinned release ZIP")
    args = parser.parse_args()
    cc = shlex.split(os.environ.get("CC", "cc"))
    if not cc:
        parser.error("CC is empty")
    compiler_version = subprocess.check_output([*cc, "--version"], text=True).splitlines()[0]
    report = {
        "sqlite": {"version": VERSION, "source_id": SOURCE_ID, "release": RELEASE,
                   "archive_sha256": ARCHIVE_SHA256, "sqlite3_c_sha256": AMALGAMATION_SHA256,
                   "archive_sha3_256": ARCHIVE_SHA3_256,
                   "sqlite3_c_sha3_256": AMALGAMATION_SHA3_256},
        "native": {"system": platform.system(), "machine": platform.machine(),
                   "compiler": compiler_version, "cflags": CFLAGS, "ldlibs": LDLIBS},
        "profiles": {},
    }
    with tempfile.TemporaryDirectory(prefix="sqlite-spatial-native-") as directory:
        work = Path(directory)
        try:
            source = prepare(work, args.archive)
        except (OSError, RuntimeError) as error:
            raise SystemExit(str(error)) from error
        for name, options in PROFILES.items():
            try:
                report["profiles"][name] = run_profile(work, cc, source, name, options)
            except (RuntimeError, subprocess.CalledProcessError) as error:
                raise SystemExit(f"{name}: {error}") from error
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
