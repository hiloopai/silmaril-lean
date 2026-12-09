"""Compare the pure writer with fresh processes of the pinned SQLite 3.54.1."""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BIN = ROOT / "corpus/elf/sqlite/x86_64"
DDL = "CREATE TABLE t(id INTEGER PRIMARY KEY, v BLOB)"
SMALL = "INSERT INTO t VALUES(7, zeroblob(8))"
MIN, MAX = -(1 << 63), (1 << 63) - 1


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def run(work):
    for line in (BIN / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        check(hashlib.sha256((BIN / name).read_bytes()).hexdigest() == digest, name)
    (work / "libsqlite3.so.0").symlink_to(BIN / "libsqlite3.so")

    def sql(path, query, readonly=False):
        command = [BIN / "sqlite3", "-batch", "-bail", "-init", "/dev/null"]
        if readonly:
            command.append("-readonly")
        return subprocess.run(command + [path], input=query + ";\n", check=True, text=True,
                              env=dict(os.environ, LD_LIBRARY_PATH=str(work)),
                              stdout=subprocess.PIPE).stdout

    check(sql(":memory:", "SELECT sqlite_version()") == "3.54.1\n", "version")
    cases = {}

    def case(name, status="refused", *, page=512, ddl=DDL, rows=SMALL, extra="",
             key=7, old=bytes(8), new=b"\xa5" * 8, mutate=None, stale=False):
        directory = work / name
        directory.mkdir()
        db = directory / "input"
        # SQLite builds fresh fixtures. Only Lean sees subsequent mutations.
        sql(db, f"PRAGMA page_size={page}; {ddl}; {rows}; {extra}")
        if mutate:
            data = bytearray(db.read_bytes())
            mutate(data)
            db.write_bytes(data)
        source = db.read_bytes()
        current = bytearray(source)
        if stale:
            current[63] ^= 1  # user_version, outside all proposed patches
        (directory / "current").write_bytes(current)
        (directory / "key").write_text(str(key))
        (directory / "old").write_bytes(old)
        (directory / "new").write_bytes(new)
        cases[directory] = (status, source, current, key, new, page)

    # Both signed extrema force nine-byte varints. Duplicate values on other rows
    # ensure a payload search alone cannot identify the row.
    for page, key, size in [(512, MIN, 8), (4096, MAX, 57), (512, -1, 473),
                            (512, 0, 474), (512, MAX, 1051), (1024, -99, 3200),
                            (4096, MIN, 12291)]:
        rows = f"INSERT INTO t VALUES({key}, zeroblob({size})),(1, zeroblob({size})),(2, x'ff')"
        case(f"row-{page}-{key}-{size}", "accepted", page=page, key=key, rows=rows,
             old=bytes(size), new=b"\xa5" * size)
    many = ("WITH RECURSIVE n(i) AS (VALUES(-80) UNION ALL SELECT i+1 FROM n WHERE i<80) "
            "INSERT INTO t SELECT i, zeroblob(32) FROM n")
    for key in [-80, 0, 80]:
        case(f"interior-{key}", "accepted", key=key, rows=many,
             old=bytes(32), new=b"\xa5" * 32)
    case("multi-overflow", "accepted", key=-81,
         rows=many + "; INSERT INTO t VALUES(-81,zeroblob(1900))",
         old=bytes(1900), new=b"\xa5" * 1900)
    pattern = bytes(i % 251 for i in range(1803))
    patterned = f"INSERT INTO t VALUES(7,x'{pattern.hex()}')"
    case("pattern", "accepted", rows=patterned, old=pattern,
         new=bytes(b ^ 0xff for b in pattern))
    case("last-byte", rows=patterned, old=pattern[:-1] + b"x", new=bytes(len(pattern)))
    case("stale", "stale", stale=True)
    case("missing", key=-7)
    case("wrong-value", old=b"x" * 8)
    case("wrong-width", old=bytes(7), new=bytes(7))
    case("grow", new=bytes(9))
    case("shrink", new=bytes(7))
    case("empty", old=b"", new=b"", rows="INSERT INTO t VALUES(7,x'')")
    case("index", extra="CREATE INDEX i ON t(v)")
    case("trigger", extra="CREATE TRIGGER tr AFTER UPDATE ON t BEGIN DELETE FROM t; END")
    case("inbound", extra="CREATE TABLE child(k REFERENCES t(id))")
    case("outbound", ddl=DDL[:-1] + " REFERENCES t(id))")
    case("check", ddl=DDL[:-1] + " CHECK(v=zeroblob(8)))")
    case("unique", ddl=DDL[:-1] + " UNIQUE)")
    case("nonnull", ddl=DDL[:-1] + " NOT NULL)")
    case("generated", ddl=DDL[:-1] + ", w AS (length(v)) STORED)")
    case("strict", ddl=DDL + " STRICT")
    case("without-rowid", ddl=DDL + " WITHOUT ROWID")
    case("text", rows="INSERT INTO t VALUES(7,'abcdefgh')")
    case("late-type", rows=SMALL + "; INSERT INTO t VALUES(8,42)")
    case("deep-tree", rows=many.replace("-80", "-2000").replace("<80", "<2000"),
         key=0, old=bytes(32), new=b"z" * 32)
    case("wal", extra="PRAGMA journal_mode=WAL")
    case("trailing", mutate=lambda b: b.extend(bytes(512)))
    case("big-page", page=8192)
    case("size-cap", rows=SMALL + "; INSERT INTO t VALUES(8,zeroblob(65536))")

    def corrupt_link(data):
        # The first overflow page of the only spilled record is page 3.
        data[1024:1028] = (3).to_bytes(4, "big")

    case("late-cycle", rows=SMALL + "; INSERT INTO t VALUES(8,zeroblob(1900))",
         mutate=corrupt_link)
    case("target-cycle", rows="INSERT INTO t VALUES(7,zeroblob(1900))",
         old=bytes(1900), new=b"\xa5" * 1900, mutate=corrupt_link)

    def share_chain(data):
        # With 1600-byte blobs both cells fit on page 2 and spill. Redirect
        # the second cell's link to the first chain, keeping both blobs equal.
        cells = [int.from_bytes(data[i:i+2], "big") + 512 for i in (520, 522)]
        check(cells[0] > cells[1] > 524, "expected two packed cells")
        data[cells[0]-4:cells[0]] = data[1020:1024]

    case("shared-chain", rows="INSERT INTO t VALUES(7,zeroblob(1600)),(8,zeroblob(1600))",
         old=bytes(1600), new=b"z" * 1600, mutate=share_chain)

    output = subprocess.run(["lake", "env", "lean", "-DautoImplicit=false",
                             "-DwarningAsError=true", "--run", HERE / "Check.lean", *cases],
                            cwd=ROOT, check=True, text=True, stdout=subprocess.PIPE).stdout
    for directory, (status, source, current, key, new, page) in cases.items():
        check(f"{directory} {status}" in output.splitlines(), f"{directory.name}: {output}")
        candidate = directory / "candidate"
        check((directory / "input").read_bytes() == source, "input changed")
        check((directory / "current").read_bytes() == current, "current changed")
        if status != "accepted":
            check(not candidate.exists(), directory.name)
            continue
        # Run the oracle only after both expected and observed admission.
        check(sql(directory / "input", "PRAGMA integrity_check", True) == "ok\n", directory.name)
        reference = directory / "reference"
        reference.write_bytes(source)
        sql(reference, f"UPDATE t SET v=x'{new.hex()}' WHERE id={key}")
        query = "SELECT id,typeof(v),hex(v) FROM t ORDER BY id"
        for db in [reference, candidate]:
            check(sql(db, "PRAGMA integrity_check", True) == "ok\n", directory.name)
        check(sql(candidate, query, True) == sql(reference, query, True), directory.name)
        actual = candidate.read_bytes()
        # SQLite also advances page one's file change counter. The pure
        # candidate must preserve that entire page and match all others.
        check(actual[page:] == reference.read_bytes()[page:], directory.name)
        check(len(actual) == len(source) and actual[:page] == source[:page], directory.name)
        # Every changed byte is necessary to obtain the verified new value.
        # Any extra edit, even to slack space on a touched page, fails.
        changes = sum(a != b for a, b in zip(source, actual))
        check(changes == len(new), directory.name)
        print(directory.name, changes, "bytes changed")
    print(f"{len(cases)} cases passed")


if __name__ == "__main__":
    subprocess.run(["lake", "--wfail", "build", "+Silmaril.Formats.Sqlite.File.RowUpdate.Thms"],
                   cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as temporary:
        run(Path(temporary))
