"""Compare detached WAL snapshots to the pinned shell opening a separate live pair."""
from pathlib import Path
import subprocess
import sys

shell, native, scratch = sys.argv[1:]
fixtures = Path("Silmaril/Formats/Sqlite/Wal/Fixtures/data")
scratch = Path(scratch)


def sql(path, statement):
    return subprocess.check_output([shell, "-batch", "-bail", path, statement], cwd=scratch)


for label in ("commit", "restart", "spill", "vacuum"):
    src, log, live, out, ref = [scratch / (label + x) for x in
                                (".base", ".log", ".live", ".output", ".reference")]
    db = (fixtures / (label + ".db")).read_bytes()
    wal = (fixtures / (label + ".db-wal")).read_bytes()
    src.write_bytes(db)
    log.write_bytes(wal)
    live.write_bytes(db)
    Path(str(live) + "-wal").write_bytes(wal)
    assert subprocess.run([native, "into", live, out], capture_output=True).returncode == 1
    assert not out.exists()
    sql(live, f"pragma page_size=1024; vacuum into '{ref.name}'")
    subprocess.run([native, "into-wal", log, "--page-size", "1024", src, out], check=True)
    assert src.read_bytes() == db and log.read_bytes() == wal
    query = """
        pragma page_size; pragma journal_mode; pragma schema_version;
        select type,name,sql from sqlite_schema order by name;
        select id,typeof(x),hex(x) from t order by id;
    """
    assert sql(out, query) == sql(ref, query)
    assert sql(out, "pragma integrity_check") == sql(ref, "pragma integrity_check") == b"ok\n"

# Invalid header magic, distinct from an ignorable stale frame tail.
log.write_bytes(bytes([wal[0] ^ 1]) + wal[1:])
out = scratch / "rejected-wal"
assert subprocess.run([native, "into-wal", log, src, out], capture_output=True).returncode == 1
assert not out.exists() and src.read_bytes() == db
