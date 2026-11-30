#!/usr/bin/env python3
"""Build and replay the standalone SQLite 3.54.1 zorder extension on Linux x86-64."""

import hashlib
import os
import platform
import re
import subprocess
import tarfile
import tempfile
import urllib.request
import zipfile
from pathlib import Path


VERSION = "3.54.1"
GIT = "57520227c95396ce39ba6ecaac8d475b78dd3964"
FOSSIL = "555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
SOURCE_ID = f"2026-10-16 14:45:20 {FOSSIL}"
SOURCE = "sqlite-src-3540100"
AMALGAMATION = "sqlite-amalgamation-3540100"
AUTOCONF = "sqlite-autoconf-3540100"
OFFICIAL_TOOLS = "sqlite-tools-linux-x64-3540100"
ZORDER = "ext/misc/zorder.c"
ARCHIVES = {
    f"{SOURCE}.zip": "877c6f4996ce7adb368686bce21638de9e3d91534832ad3d9d119037d1bc22ad",
    f"{AMALGAMATION}.zip": "92281c86e2957f9b9305890f9ac04204caa7b677cc868dc326d942689df28e30",
    f"{AUTOCONF}.tar.gz": "b6ced585c750916b1052667239a12c25a7ff34e7f06e1e6e01ecb0427657d9c4",
    f"{OFFICIAL_TOOLS}.zip": "555635de98534d87a67ee2e6e1b0d79f494b1b33b223477d3e7a8ea0c66e416f",
}
SQL_BITS = 63


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def download(url):
    with urllib.request.urlopen(url, timeout=60) as response:
        return response.read()


def verify_inputs(work):
    for name, expected in ARCHIVES.items():
        data = download(f"https://sqlite.org/2026/{name}")
        actual = hashlib.sha3_256(data).hexdigest()
        require(actual == expected, f"{name} SHA3-256: expected {expected}, got {actual}")
        (work / name).write_bytes(data)
        print(f"SHA3-256 {name} {actual}", flush=True)

    tag = f"refs/tags/version-{VERSION}"
    ref = subprocess.check_output(
        ["git", "ls-remote", "--exit-code", "https://github.com/sqlite/sqlite.git", tag],
        text=True, timeout=60,
    ).strip()
    require(ref == f"{GIT}\t{tag}", f"Unexpected SQLite tag: {ref}")
    mirror_source = download(f"https://raw.githubusercontent.com/sqlite/sqlite/{GIT}/{ZORDER}")

    with zipfile.ZipFile(work / f"{SOURCE}.zip") as archive:
        require(archive.read(f"{SOURCE}/VERSION").decode().strip() == VERSION, "Source VERSION differs")
        require(archive.read(f"{SOURCE}/manifest.uuid").decode().strip() == FOSSIL, "Fossil ID differs")
        manifest = archive.read(f"{SOURCE}/manifest")
        annotation = b"# Remove this line to create a well-formed Fossil manifest.\n"
        require(manifest.endswith(annotation), "Expected annotated Fossil manifest")
        require(hashlib.sha3_256(manifest.removesuffix(annotation)).hexdigest() == FOSSIL,
                "Fossil manifest SHA3-256 differs")
        source = archive.read(f"{SOURCE}/{ZORDER}")
        source_hash = hashlib.sha3_256(source).hexdigest()
        require(f"F {ZORDER} {source_hash}".encode() in manifest.splitlines(), "zorder file card differs")
        require(source == mirror_source, "Canonical and Git mirror zorder.c differ")
        (work / "zorder.c").write_bytes(source)
    print(f"Git {GIT}, Fossil {FOSSIL}, zorder.c SHA3-256 {source_hash}", flush=True)

    with (zipfile.ZipFile(work / f"{AMALGAMATION}.zip") as amalgamation,
          tarfile.open(work / f"{AUTOCONF}.tar.gz") as autoconf):
        for names in (amalgamation.namelist(), autoconf.getnames()):
            require(all(Path(name).name != "zorder.c" for name in names), "Bundled zorder.c")
        for name in ("sqlite3.c", "sqlite3.h", "sqlite3ext.h", "shell.c"):
            data = amalgamation.read(f"{AMALGAMATION}/{name}")
            with autoconf.extractfile(f"{AUTOCONF}/{name}") as member:
                require(data == member.read(), f"Autoconf and amalgamation {name} differ")
            require(not re.search(rb'sqlite3_zorder_init|"(?:un)?zorder"', data),
                    f"Found zorder registration in {name}")
            (work / name).write_bytes(data)
    with zipfile.ZipFile(work / f"{OFFICIAL_TOOLS}.zip") as archive:
        official = work / "sqlite3-official"
        official.write_bytes(archive.read("sqlite3"))
        official.chmod(0o755)


def shell(binary, sql, load=False):
    script = ".load ./zorder.so sqlite3_zorder_init\n" if load else ""
    return subprocess.run(
        [str(binary), "-init", os.devnull, "-batch", "-bail", "-noheader", "-list", ":memory:"],
        cwd=binary.parent, input=script + sql, text=True, capture_output=True, timeout=60,
    )


def rows(binary, sql, load=False):
    result = shell(binary, sql, load)
    require(result.returncode == 0 and not result.stderr, f"{binary.name}: {result.stderr.strip()}")
    return result.stdout.splitlines()


def expect_error(binary, sql, message, *, load=True, kind="Error"):
    result = shell(binary, sql + "\n", load)
    observed = re.search(rf"^{kind} near line \d+: (.*)$", result.stderr, re.MULTILINE)
    require(result.returncode == 1 and not result.stdout and observed and observed[1] == message,
            f"{sql} expected {kind.lower()} {message!r}, got {result.returncode}: {result.stderr.strip()}")


def check_runtime(binary):
    identity = rows(binary, "SELECT sqlite_version() || '|' || sqlite_source_id();\n")
    require(identity == [f"{VERSION}|{SOURCE_ID}"], f"{binary.name} runtime ID: {identity}")
    for name, args in (("zorder", "1,2"), ("unzorder", "9,2,1")):
        expect_error(binary, f"SELECT {name}({args});", f"no such function: {name}",
                     load=False, kind="Parse error")
    smoke = rows(binary, "SELECT zorder(1,2), unzorder(9,2,0), unzorder(9,2,1);\n", load=True)
    require(smoke == ["9|1|2"], f"{binary.name} extension smoke result: {smoke}")
    print(f"{binary.name}: {identity[0]}, both functions absent before load; load passed", flush=True)


def width(n, axis):
    return SQL_BITS // n + (axis < SQL_BITS % n)


def encode(coords):
    n = len(coords)
    return sum(((value >> digit) & 1) << (axis + n * digit)
               for axis, value in enumerate(coords) for digit in range(width(n, axis)))


def extract(code, n, axis):
    return sum(((code >> (axis + n * digit)) & 1) << digit for digit in range(width(n, axis)))


def args(values):
    return ",".join(map(str, values))


def check_bits(binary):
    codes = [0, (1 << SQL_BITS) - 1, 0x5555555555555555, 0x2AAAAAAAAAAAAAAA]
    codes.extend(1 << p for p in range(SQL_BITS))
    for n in range(2, 25):
        digits = args(f"unzorder(z,{n},{i})" for i in range(n))
        statements = []
        expected = []
        for code in codes:
            coords = [extract(code, n, i) for i in range(n)]
            statements.append(f"WITH encoded(z) AS (VALUES(zorder({args(coords)}))) "
                              f"SELECT typeof(z), z, {digits} FROM encoded;")
            expected.append("|".join(map(str, ["integer", encode(coords), *coords])))
            statements.append(f"WITH code(z) AS (VALUES({code})) SELECT zorder({digits}) FROM code;")
            expected.append(str(code))
        actual = rows(binary, "\n".join(statements) + "\n", load=True)
        require(len(actual) == len(expected), f"n={n}: expected {len(expected)} rows, got {len(actual)}")
        for statement, want, got in zip(statements, expected, actual):
            require(got == want, f"{statement}\nExpected {want}; got {got}")
    print(f"Bit pattern and both roundtrip checks passed for {len(codes)} codes at each dimension 2–24",
          flush=True)


def check_errors(binary):
    for values in ([], [0], [0] * 25):
        expect_error(binary, f"SELECT zorder({args(values)});",
                     "zorder() needs between 2 and 24 arguments4")
    for values in ([0, 2], [0, 2, 0, 0]):
        expect_error(binary, f"SELECT unzorder({args(values)});",
                     "wrong number of arguments to function unzorder()", kind="Parse error")
    for n in (1, 25):
        expect_error(binary, f"SELECT unzorder(0,{n},0);",
                     "N argument to unzorder(Z,N,K) should be between 2 and 24")
    for n in (2, 24):
        for axis in (-1, n):
            expect_error(binary, f"SELECT unzorder(0,{n},{axis});",
                         "K argument to unzorder(Z,N,K) should be between 0 and N-1")
    for n, axis, ordinal in ((2, 0, "1st"), (2, 1, "2nd"), (24, 14, "15th"), (24, 15, "16th")):
        values = [0] * n
        values[axis] = 1 << width(n, axis)
        expect_error(binary, f"SELECT zorder({args(values)});",
                     f"the {ordinal} argument to zorder() ({values[axis]}) is too large "
                     f"for a 64-bit {n}-dimensional Morton code")
    print("SQL arity, dimension, index and uneven-width overflow errors passed", flush=True)


def main():
    require((platform.system(), platform.machine()) == ("Linux", "x86_64"),
            "This replay uses SQLite's official Linux x86-64 shell")
    cc = os.environ.get("CC", "cc")
    compiler = subprocess.check_output([cc, "--version"], text=True).splitlines()[0]
    print(f"{platform.platform()}, Python {platform.python_version()}, {compiler}", flush=True)
    with tempfile.TemporaryDirectory(prefix="sqlite-zorder-") as tmp:
        work = Path(tmp)
        verify_inputs(work)
        subprocess.run([cc, "-O2", "shell.c", "sqlite3.c", "-o", "sqlite3-built",
                        "-ldl", "-lpthread", "-lm"], cwd=work, check=True)
        # The pinned decoder leaves its required callback parameter argc unused.
        subprocess.run([cc, "-O2", "-fPIC", "-shared", "-I.", "-Wall", "-Wextra", "-Werror",
                        "-Wno-unused-parameter", "zorder.c", "-o", "zorder.so"], cwd=work, check=True)
        check_runtime(work / "sqlite3-official")
        binary = work / "sqlite3-built"
        check_runtime(binary)
        check_bits(binary)
        check_errors(binary)


if __name__ == "__main__":
    main()
