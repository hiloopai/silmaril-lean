"""From the repository root, run python3 tests/formats/sqlite-vacuum-undo/check.py."""
from pathlib import Path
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

    assert sql(shell, src, "pragma page_size").strip() == str(target_size)
    check_model(tmp, cases)
    print(f"Passed {len(cases)} model cases at page size {size} (VACUUM to {target_size})")


def main():
    subprocess.run([LAKE, "build", "--wfail", "+Silmaril.Formats.Sqlite.Vacuum.Undo.Defs"],
                   check=True)
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        shell = tmp / "sqlite3"
        subprocess.run(["cc", "-O0", "-DSQLITE_THREADSAFE=1", AMALG / "shell.c",
                        AMALG / "sqlite3.c", "-ldl", "-lm", "-lpthread", "-o", shell], check=True)
        assert sql(shell, ":memory:", "select sqlite_source_id();").strip() == SOURCE
        subprocess.run([LAKE, "build", "--wfail", "+Silmaril.Machine.SQLite.Spec.Vacuum.Playback.Thms"],
                       check=True)
        for geometry in [(512, 512, 1024), (4096, 512, 512), (65536, 4096, 65536)]:
            exercise(shell, tmp, *geometry)
        print("SQLite undo recovery passed")


if __name__ == "__main__":
    main()
