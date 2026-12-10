"""Run python3 tests/formats/sqlite-vacuum-undo/check.py [--unix] from the root."""
from pathlib import Path
import argparse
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


class InjectedError(OSError):
    """Only deliberately injected failures may be caught by the experiment."""


def unix_trials(shell, original, replacement, undo):
    """Exercise DELETE journal ordering in a fresh directory for each fault."""
    import errno
    import fcntl
    import select

    def exclusive(file):
        # Locking.Defs gives the pending byte, reserved byte and 510 shared
        # bytes. This experiment acquires them atomically in one request.
        fcntl.lockf(file, fcntl.LOCK_EX | fcntl.LOCK_NB, 512, 1 << 30)

    with tempfile.TemporaryDirectory() as directory:
        db = Path(directory) / "busy"
        db.write_bytes(original)
        with subprocess.Popen([shell, "-batch", "-bail", db], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE) as reader:
            reader.stdin.write(b"begin; select count(*) from sqlite_schema;\n")
            reader.stdin.flush()
            assert select.select([reader.stdout], [], [], 10)[0], "reader did not respond"
            assert reader.stdout.readline().strip().isdigit()
            with db.open("r+b", buffering=0) as file:
                try:
                    exclusive(file)
                except OSError as exc:
                    assert exc.errno in (errno.EACCES, errno.EAGAIN)
                else:
                    raise AssertionError("exclusive lock succeeded during a SQLite read")
                reader.communicate(b"rollback;\n", timeout=10)
                assert reader.returncode == 0
                exclusive(file)
                assert file.read() == original and not db.with_name("busy-journal").exists()

    # The expected state when the lock is released. A failed last directory
    # sync leaves a visible commit with unknown persistence across power loss.
    cases = {
        "stale": "refused",
        "write-body": "unchanged",
        "sync-body": "unchanged",
        "sync-create": "unchanged",
        "activate": "unchanged",
        "sync-active": "recover",
        "write-db": "recover",
        "truncate": "recover",
        "sync-db": "recover",
        "unlink": "recover",
        "sync-delete": "uncertain",
        None: "committed",
    }
    for fault, expected in cases.items():
        with tempfile.TemporaryDirectory() as directory:
            db = Path(directory) / "trial"
            hot = db.with_name("trial-journal")
            db.write_bytes(original)
            inode = db.stat().st_ino
            state = "refused"

            def before(call):
                if call == fault:
                    raise InjectedError(call)

            def write(file, data, call):
                # Force a real partial overwrite, including a torn magic
                # during activation. Unrelated short writes fail the test.
                length = len(data) // 2 if call == fault else len(data)
                if os.pwrite(file.fileno(), data[:length], 0) != length:
                    raise OSError("unexpected short write")
                if length != len(data):
                    raise InjectedError(call)

            def sync_directory(call):
                before(call)
                fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
                try:
                    os.fsync(fd)
                finally:
                    os.close(fd)

            with db.open("r+b", buffering=0) as file:
                exclusive(file)
                preimage = bytes([original[0] ^ 1]) + original[1:] if fault == "stale" else original
                if file.read() == preimage:
                    state = "unchanged"
                    try:
                        with hot.open("xb", buffering=0) as journal:
                            write(journal, bytes(12) + undo[12:], "write-body")
                            before("sync-body")
                            os.fsync(journal.fileno())
                            sync_directory("sync-create")
                            write(journal, undo[:12], "activate")
                            state = "recover"
                            before("sync-active")
                            os.fsync(journal.fileno())
                            write(file, replacement, "write-db")
                            before("truncate")
                            file.truncate(len(replacement))
                            before("sync-db")
                            os.fsync(file.fileno())
                        before("unlink")
                        hot.unlink()
                        state = "uncertain"
                        sync_directory("sync-delete")
                        state = "committed"
                    except InjectedError as exc:
                        assert str(exc) == fault
                assert state == expected, (fault, state)
                reader = subprocess.run([shell, "-bail", db, "pragma schema_version"],
                                        capture_output=True, timeout=10)
                assert reader.returncode != 0 and b"locked" in reader.stderr, fault

            if state in ("refused", "unchanged"):
                assert db.read_bytes() == original, fault
            if state == "refused":
                assert not hot.exists()
            if state == "recover":
                assert hot.read_bytes() == undo
            trace = sql(shell, db, "pragma integrity_check", trace=True)
            assert "ok" in trace.splitlines(), fault
            if state == "recover":
                assert "xWrite(trial," in trace and "xSync(trial," in trace, fault
                assert not hot.exists()
            visible = replacement if state in ("uncertain", "committed") else original
            assert db.stat().st_ino == inode and db.read_bytes() == visible, fault
    return 1 + len(cases)


def exercise(shell, tmp, size, sector, target_size, unix):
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
    if unix:
        count = unix_trials(shell, original, compact, journal)
        print(f"Passed {count} Unix rollback cases at page size {size}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--unix", action="store_true", help="test POSIX locking and injected I/O faults")
    args = parser.parse_args()
    subprocess.run([LAKE, "build", "--wfail", "+Silmaril.Formats.Sqlite.Vacuum.Undo.Defs"],
                   check=True)
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        shell = tmp / "sqlite3"
        subprocess.run(["cc", "-O0", "-DSQLITE_THREADSAFE=1", AMALG / "shell.c",
                        AMALG / "sqlite3.c", "-ldl", "-lm", "-lpthread", "-o", shell], check=True)
        assert sql(shell, ":memory:", "select sqlite_source_id();").strip() == SOURCE
        for geometry in [(512, 512, 1024), (4096, 512, 512), (65536, 4096, 65536)]:
            exercise(shell, tmp, *geometry, args.unix)
        print("SQLite undo recovery passed")


if __name__ == "__main__":
    main()
