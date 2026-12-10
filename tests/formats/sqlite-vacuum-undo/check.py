"""From the repository root, run python3 tests/formats/sqlite-vacuum-undo/check.py."""
from pathlib import Path
import os
import subprocess
import tempfile

AMALG = Path("corpus/sqlite/upstream/sqlite-amalgamation-3540100")
DRIVER = Path(__file__).with_name("Encode.lean")
LAKE = os.environ.get("LAKE", "lake")
SOURCE = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"


def sql(shell, db, stmt, trace=False):
    flags = ["-vfstrace"] if trace else []
    return subprocess.check_output([shell, *flags, "-batch", "-bail", db, stmt],
                                   stderr=subprocess.STDOUT, text=True)


def exercise(shell, tmp, size, sector, target_size):
    src = tmp / f"source-{size}"
    sql(shell, src, f"""
        pragma page_size={size};
        pragma user_version=73;
        create table gone(y);
        insert into gone values(zeroblob({4 * size}));
        create table t(k integer primary key, x blob unique);
        insert into t values(-123,randomblob({size + 1}));
        drop table gone;
    """)
    original = src.read_bytes()
    encoded = tmp / f"undo-{size}"
    subprocess.run([LAKE, "env", "lean", "-DwarningAsError=true", "--run",
                    DRIVER, src, str(sector), encoded], check=True)
    assert src.read_bytes() == original
    journal = encoded.read_bytes()
    assert len(journal) == sector + (size + 8) * (len(original) // size) + 8
    sql(shell, src, f"pragma page_size={target_size};vacuum;")
    compact = src.read_bytes()
    # Simulate states after an undo file is durable. Nothing here implements
    # journal activation, commit, a power failure or a live locking protocol.
    for damaged in [
        original,
        compact[:size + 137] + original[size + 137:],
        compact,
        compact[:target_size],
        original + bytes(size),
    ]:
        live = tmp / "replay"
        live.write_bytes(damaged)
        hot = tmp / "replay-journal"
        hot.write_bytes(journal)
        trace = sql(shell, live, "pragma integrity_check;", trace=True)
        assert "xLock(replay,EXCLUSIVE)" in trace
        assert "xWrite(replay," in trace and "xSync(replay," in trace
        assert "ok" in trace.splitlines()
        assert not hot.exists()
        assert live.read_bytes() == original, (size, sector, target_size)


def main():
    subprocess.run([LAKE, "build", "--wfail", "+Silmaril.Formats.Sqlite.Vacuum.Undo.Defs"],
                   check=True)
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        shell = tmp / "sqlite3"
        subprocess.run(["cc", "-O0", "-DSQLITE_THREADSAFE=1", AMALG / "shell.c",
                        AMALG / "sqlite3.c", "-ldl", "-lm", "-lpthread", "-o", shell], check=True)
        assert sql(shell, ":memory:", "select sqlite_source_id();").strip() == SOURCE
        for geometry in [(512, 512, 1024), (4096, 512, 512), (65536, 4096, 65536)]:
            exercise(shell, tmp, *geometry)
        print("SQLite undo recovery passed")


if __name__ == "__main__":
    main()
