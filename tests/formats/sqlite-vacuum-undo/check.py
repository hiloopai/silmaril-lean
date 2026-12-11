"""Run python3 tests/formats/sqlite-vacuum-undo/check.py [--unix] from the root."""
from contextlib import ExitStack
from pathlib import Path
import argparse
import errno
import select
import os
import subprocess
import tempfile

AMALG = Path("corpus/sqlite/upstream/sqlite-amalgamation-3540100")
DRIVER = Path(__file__).with_name("Encode.lean")
LAKE = os.environ.get("LAKE", "lake")
SOURCE = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
SEED = 0xfffffff0


def checksum(payload):
    return (SEED + sum(payload[i] for i in range(len(payload) - 200, 0, -200))) % 2**32


def check_layout(journal, original, size, sector):
    """Inspect the active segment independently of Lean and SQLite playback."""
    def word(offset):
        return int.from_bytes(journal[offset:offset + 4], "big")

    count, remainder = divmod(len(original), size)
    assert remainder == 0 and 0 < count < 0xffffffff
    assert len(journal) == sector + (size + 8) * count + 8
    assert journal[:8] == bytes.fromhex("d9 d5 05 f9 20 a1 63 d7")
    assert [word(i) for i in range(8, 28, 4)] == [count, SEED, count, sector, size]
    assert journal[28:sector] == bytes(sector - 28)
    for k in range(count):
        start = sector + k * (size + 8)
        end = start + 4 + size
        payload = journal[start + 4:end]
        assert word(start) == k + 1
        assert payload == original[k * size:(k + 1) * size]
        assert word(end) == checksum(payload)
    assert journal[-8:] == bytes(8)


def checksum_controls(shell, tmp, journal, original, size, sector):
    # Only the low byte of user_version differs on disk. The original has
    # version 73, the disk image 75, and the unsampled mutation 72.
    disk = bytearray(original)
    assert disk[63] == 73
    disk[63] = 75
    start = sector + 4
    cases = []
    for offset, accepted in [(63, True), (size - 200, False)]:
        altered = bytearray(journal)
        altered[start + offset] ^= 1
        assert (checksum(altered[start:start + size]) == checksum(original[:size])) == accepted
        live, hot = tmp / "probe", tmp / "probe-journal"
        live.write_bytes(disk)
        hot.write_bytes(altered)
        trace = sql(shell, live, "pragma integrity_check;", trace=True)
        assert "xLock(probe,EXCLUSIVE)" in trace
        assert ("xWrite(probe," in trace) == accepted
        assert "ok" in trace.splitlines() and not hot.exists()
        expected = bytearray(disk)
        if accepted:
            expected[63] = 72
        assert live.read_bytes() == expected
        assert sql(shell, live, "pragma user_version;").strip() == str(expected[63])

        cases.append((altered, disk, expected if accepted else None))
    return cases


def check_model(tmp, cases):
    """Run the read-only model on copies, independently of stock recovery."""
    args = []
    for i, case in enumerate(cases):
        for name, data in zip(("undo", "working", "expected"), case):
            if data is None:
                args.append("-")
            else:
                path = tmp / f"model-{i}-{name}"
                path.write_bytes(data)
                args.append(path)
    subprocess.run([LAKE, "env", "lean", "-DwarningAsError=true", "--run",
                    DRIVER.with_name("Playback.lean"), *args], check=True)


def sql(shell, db, stmt, trace=False):
    flags = ["-vfstrace"] if trace else []
    return subprocess.check_output([shell, *flags, "-batch", "-bail", "-init", "/dev/null", db, stmt],
                                   stderr=subprocess.STDOUT, text=True)


# Independent expected trace and failure classes for the Lean controller.
STOPS = {
    "lock": "refused", "checkSource": "refused",
    "create": "untouched", "writeBody": "untouched", "syncBody": "untouched", "syncCreate": "untouched",
    "activate": "inspectJournal",
    "syncActive": "recover", "closeJournal": "recover",
    "writeDb": "recover", "truncateDb": "recover", "syncDb": "recover",
    "unlink": "uncertain", "syncDelete": "uncertain",
}
ORDER = list(STOPS)


def drive(process, perform):
    """The Lean controller requests operations. The backend acknowledges each."""
    print("run", file=process.stdin, flush=True)
    calls = []
    while True:
        if not select.select([process.stdout], [], [], 30)[0]:
            raise TimeoutError("rollback controller did not respond")
        line = process.stdout.readline()
        match [part.rsplit(".", 1)[-1] for part in line.split()]:
            case ["op", name]:
                assert name == ORDER[len(calls)], (name, calls)
                calls.append(name)
                print("ok" if perform(name) else "fail", file=process.stdin, flush=True)
            case ["stop", name, status]:
                assert name == calls[-1]
                return calls, status
            case ["committed"]:
                return calls, "committed"
            case _:
                raise ValueError(f"unexpected controller reply {line!r}")


class Scratch:
    """Unix backend. The caller supplies bytes only. No external filename."""

    def __init__(self, stack, original, replacement, undo):
        self.stack = stack
        folder = Path(stack.enter_context(tempfile.TemporaryDirectory()))
        self.path = folder / "trial"
        self.hot = folder / "trial-journal"
        self.directory = os.open(folder, os.O_DIRECTORY)
        stack.callback(os.close, self.directory)
        self.db = stack.enter_context(self.path.open("x+b", buffering=0))
        self.inode = os.fstat(self.db.fileno()).st_ino
        self.preimage = original
        self.replacement = replacement
        self.undo = undo
        self.locked = False
        self.journal = None
        if self.db.write(original) != len(original):
            raise OSError("short write creating scratch database")
        os.fsync(self.db.fileno())
        os.fsync(self.directory)

    def perform(self, op, short=False):
        import fcntl

        def write(file, data):
            part = data[:len(data) // 2] if short else data
            return os.pwrite(file.fileno(), part, 0) == len(data)

        if op == "lock":
            try:
                fcntl.lockf(self.db, fcntl.LOCK_EX | fcntl.LOCK_NB, 512, 1 << 30)
            except OSError as err:
                if err.errno not in (errno.EACCES, errno.EAGAIN):
                    raise
                return False
            self.locked = True
            return True

        assert self.locked
        match op:
            case "checkSource":
                self.db.seek(0)
                return self.db.read() == self.preimage
            case "create":
                try:
                    self.journal = self.stack.enter_context(self.hot.open("xb", buffering=0))
                except FileExistsError:
                    return False
            case "writeBody":
                # hasHotJournal screens on byte zero. Sync the rest of the
                # magic, count, original size and records before activating.
                return write(self.journal, b"\0" + self.undo[1:])
            case "syncBody" | "syncActive":
                os.fsync(self.journal.fileno())
            case "syncCreate" | "syncDelete":
                os.fsync(self.directory)
            case "activate":
                return write(self.journal, self.undo[:1])
            case "closeJournal":
                self.journal.close()
            case "writeDb":
                return write(self.db, self.replacement)
            case "truncateDb":
                os.ftruncate(self.db.fileno(), len(self.replacement))
            case "syncDb":
                os.fsync(self.db.fileno())
            case "unlink":
                self.hot.unlink()
            case _:
                raise ValueError(op)
        return True

    def release(self):
        if self.journal is not None:
            self.journal.close()
        self.db.close()  # Also releases the POSIX lock. Never discard undo here.


def trial(controller, shell, reopen, original, replacement, undo, fault, when):
    with ExitStack() as stack:
        backend = Scratch(stack, original, replacement, undo)
        path, hot = backend.path, backend.hot
        if when in ("reader", "writer"):
            reader = stack.enter_context(subprocess.Popen(
                [shell, "-batch", "-bail", "-init", "/dev/null", path], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
            begin = b"begin" if when == "reader" else b"begin immediate"
            reader.stdin.write(begin + b"; select count(*) from sqlite_schema;\n")
            reader.stdin.flush()
            assert select.select([reader.stdout], [], [], 10)[0]
            assert reader.stdout.readline().strip().isdigit()
        elif when == "stale":
            backend.preimage = original[:-1] + bytes([original[-1] ^ 1])
        elif when == "exists":
            hot.write_bytes(b"\0existing")

        def perform(op):
            if op == "activate":
                assert backend.locked
                assert os.pread(backend.db.fileno(), len(original) + 1, 0) == backend.preimage == original
                assert hot.read_bytes() == b"\0" + undo[1:]
            if op == fault and when == "before":
                return False
            ok = backend.perform(op, short=(op == fault and when == "short"))
            if op == "activate" and ok:
                # Inspect the complete effect even when we withhold its acknowledgement.
                assert hot.read_bytes() == undo
            if op == fault and when == "after":
                assert ok
                return False
            return ok

        calls, outcome = drive(controller, perform)
        expected = ORDER if fault is None else ORDER[:ORDER.index(fault) + 1]
        assert calls == expected and outcome == STOPS.get(fault, "committed"), (fault, when, calls, outcome)
        if when in ("reader", "writer"):
            assert not backend.locked
            reader.communicate(b"rollback;\n", timeout=10)
            assert reader.returncode == 0
        if backend.locked:
            blocked = subprocess.run([shell, "-bail", "-init", "/dev/null", path, "pragma schema_version"],
                                     capture_output=True, timeout=10)
            assert blocked.returncode != 0 and b"locked" in blocked.stderr
        backend.release()

        # Independently predict disk state, including errors reported *after*
        # activation or unlink. The failed op is never acknowledged by Lean.
        effected = calls if fault is None or when == "after" else calls[:-1]
        deleted = "unlink" in effected
        active = "activate" in effected and not deleted
        if when == "exists":
            assert hot.read_bytes() == b"\0existing"
        elif deleted or "create" not in effected:
            assert not hot.exists()
        elif active:
            assert hot.read_bytes() == undo
        else:
            staged = b"\0" + undo[1:]
            if fault == "writeBody" and when == "short":
                assert hot.read_bytes() == staged[:len(staged) // 2]
            else:
                assert hot.read_bytes() == (staged if "writeBody" in effected else b"")

        if "truncateDb" in effected:
            expected_bytes = replacement
        elif "writeDb" in effected:
            expected_bytes = replacement + original[len(replacement):]
        elif fault == "writeDb" and when == "short":
            n = len(replacement) // 2
            expected_bytes = replacement[:n] + original[n:]
        else:
            expected_bytes = original
        assert path.read_bytes() == expected_bytes, (fault, when)

        # A failed recovery attempt must leave the active journal available.
        # Only the injected pager reopens the file after lock release.
        if active:
            refused = reopen(path, readonly=True)
            assert refused.returncode and "readonly" in refused.stdout
            assert hot.read_bytes() == undo and path.read_bytes() == expected_bytes
        result = reopen(path, readonly=False)
        result.check_returncode()
        trace = result.stdout
        assert "ok" in trace.splitlines()
        if active:
            assert "xLock(trial,EXCLUSIVE)" in trace and "xWrite(trial," in trace and "xSync(trial," in trace
            assert not hot.exists()
        else:
            assert "xWrite(trial," not in trace
        assert path.stat().st_ino == backend.inode
        assert path.read_bytes() == (replacement if deleted else original), (fault, when)


def unbound_trial(controller, shell, original, undo):
    """An intact journal for a different source can pass every reply through activation."""
    checked = bytearray(original)
    checked[63] ^= 1  # user_version, outside the checksum samples
    with ExitStack() as stack:
        backend = Scratch(stack, bytes(checked), original, undo)

        def perform(op):
            if op == "syncActive":
                return False  # Stop immediately after acknowledged activation.
            return backend.perform(op)

        calls, outcome = drive(controller, perform)
        assert calls == ORDER[:ORDER.index("syncActive") + 1] and outcome == "recover"
        assert backend.locked and os.pread(backend.db.fileno(), len(checked) + 1, 0) == checked
        assert backend.hot.read_bytes() == undo
        backend.release()
        trace = sql(shell, backend.path, "pragma integrity_check", trace=True)
        assert "xWrite(trial," in trace and "ok" in trace.splitlines()
        assert not backend.hot.exists() and backend.path.read_bytes() == original != checked


def unix_trials(shell, original, replacement, undo):
    def reopen(path, *, readonly):
        flags = ["-readonly"] if readonly else ["-vfstrace"]
        return subprocess.run([shell, "-batch", "-bail", "-init", "/dev/null",
                               *flags, path, "pragma integrity_check"], timeout=20,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    cases = [(op, when) for op in ORDER for when in ("before", "after")]
    cases += [(op, "short") for op in ("writeBody", "activate", "writeDb")]
    cases += [("lock", "reader"), ("lock", "writer"), ("checkSource", "stale"),
              ("create", "exists"), (None, "success")]
    driver = DRIVER.with_name("Drive.lean")
    with subprocess.Popen([LAKE, "env", "lean", "-DwarningAsError=true", "--run", driver],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as controller:
        for fault, when in cases:
            trial(controller, shell, reopen, original, replacement, undo, fault, when)
        unbound_trial(controller, shell, original, undo)
        controller.stdin.close()
        assert controller.wait(timeout=10) == 0
    return len(cases) + 1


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
    observe = """
        pragma user_version;
        select type,name,tbl_name,sql from sqlite_schema order by name;
        select k,typeof(x),hex(x) from t order by k;
    """
    assert sql(shell, src, "pragma integrity_check") == "ok\n"
    rows = sql(shell, src, observe)
    original = src.read_bytes()
    encoded = tmp / f"undo-{size}"
    subprocess.run([LAKE, "env", "lean", "-DwarningAsError=true", "--run",
                    DRIVER, src, str(sector), encoded], check=True)
    assert src.read_bytes() == original
    journal = encoded.read_bytes()
    check_layout(journal, original, size, sector)
    cases = checksum_controls(shell, tmp, journal, original, size, sector)
    # Model-only cases. Empty working bytes need no parse. An inactive
    # header, missing tail or duplicate page number must yield no result.
    second = sector + size + 8
    duplicate = journal[:second] + journal[sector:sector + 4] + journal[second + 4:]
    cases.append((journal, b"", original))
    for invalid in (b"\0" + journal[1:], journal[:-1], duplicate):
        cases.append((invalid, original, None))
    sql(shell, src, f"pragma page_size={target_size};vacuum;")
    assert sql(shell, src, "pragma integrity_check") == "ok\n"
    assert sql(shell, src, observe) == rows
    compact = src.read_bytes()
    # Isolate pager playback from the optional Unix ordering trials below.
    for damaged in [
        original,
        compact[:size + 137] + original[size + 137:],
        compact,
        compact[:target_size],
        original + bytes(size),
    ]:
        cases.append((journal, damaged, original))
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

    assert sql(shell, src, "pragma page_size").strip() == str(target_size)
    check_model(tmp, cases)
    print(f"Passed {len(cases)} model cases at page size {size} (VACUUM to {target_size})")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--unix", action="store_true", help="test POSIX locking and injected I/O faults")
    args = parser.parse_args()
    targets = ["+Silmaril.Formats.Sqlite.Vacuum.Undo.Defs"]
    if args.unix:
        targets.append("+Silmaril.Formats.Sqlite.Vacuum.Rollback.Thms")
        targets.append("+Silmaril.Machine.SQLite.Spec.Vacuum.Activation.Thms")
    subprocess.run([LAKE, "build", "--wfail", *targets], check=True)
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        shell = tmp / "sqlite3"
        subprocess.run(["cc", "-O0", "-DSQLITE_THREADSAFE=1", AMALG / "shell.c",
                        AMALG / "sqlite3.c", "-ldl", "-lm", "-lpthread", "-o", shell], check=True)
        assert sql(shell, ":memory:", "select sqlite_source_id();").strip() == SOURCE
        subprocess.run([LAKE, "build", "--wfail", "+Silmaril.Machine.SQLite.Spec.Vacuum.Playback.Thms"],
                       check=True)
        for geometry in [(512, 512, 1024), (4096, 512, 512), (65536, 4096, 65536)]:
            exercise(shell, tmp, *geometry, args.unix)
        print("SQLite undo recovery passed")


if __name__ == "__main__":
    main()
