"""Project selected pinned Unix VFS observations into the pure admission test."""
from contextlib import ExitStack
from hashlib import sha256
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
fixture = runpy.run_path(str(HERE / "clustered.py"))


def identity(path):
    s = path.stat()
    return f"{s.st_dev}:{s.st_ino}"


def ready(proc, sql):
    proc.stdin.write(sql + "\n.print ready\n")
    proc.stdin.flush()
    for line in proc.stdout:
        if line == "ready\n":
            return
    raise RuntimeError("shell exited before the barrier")


def observe(shell, folder, kind, data):
    folder.mkdir()
    src, dest = folder / "src", folder / "out"
    src.write_bytes(data)
    src_id = identity(src)
    if kind in ("empty", "linked", "busy-empty"):
        dest.touch()
    if kind == "linked":
        os.link(dest, folder / "other")
    prior = identity(dest) if dest.exists() else None

    with ExitStack() as stack:
        def connect():
            return stack.enter_context(subprocess.Popen(
                ["stdbuf", "-oL", shell, "-init", "/dev/null", "-batch", "-bail", "-vfstrace", "src"],
                cwd=folder, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT))

        main = connect()
        ready(main, ".timeout 0\npragma auto_vacuum=incremental; pragma page_size=1024;")
        assert src.read_bytes() == data
        if kind.startswith("busy"):
            other = connect()
            ready(other, "begin exclusive;")
        txn = "begin;" if kind == "transaction" else ""
        trace, _ = main.communicate(txn + "vacuum main into 'out';\n", timeout=15)
        if kind.startswith("busy"):
            other.communicate("rollback;\n", timeout=15)
            assert other.returncode == 0

    (folder / "trace").write_text(trace.replace(str(folder), "<case>"))
    assert src.read_bytes() == data and identity(src) == src_id
    assert "xWrite(src," not in trace and "xTruncate(src," not in trace
    if kind == "transaction":
        assert main.returncode and "within a transaction" in trace
        assert "xOpen(out," not in trace and not dest.exists()
        return f"{kind} {src_id} - - absent - -"

    assert prior is None or identity(dest) == prior
    opened = trace.index("xOpen(out,flags=0x106) -> SQLITE_OK")
    sized = trace.index("xFileSize(out) -> SQLITE_OK, size=0")
    lock = trace.index("xLock(src,SHARED) -> ")
    closed = trace.index("xClose(out) -> SQLITE_OK")
    assert opened < sized < lock < closed
    if kind.startswith("busy"):
        assert main.returncode and trace[lock:].startswith("xLock(src,SHARED) -> SQLITE_BUSY")
        assert "xWrite(" not in trace and dest.read_bytes() == b""
        grant = "busy"
    else:
        assert main.returncode == 0 and trace[lock:].startswith("xLock(src,SHARED) -> SQLITE_OK")
        assert lock < trace.index("xLock(out,EXCLUSIVE) -> SQLITE_OK") < trace.index("xWrite(out,") < closed
        assert closed < trace.index("xUnlock(src,NONE) -> SQLITE_OK", lock)
        assert sha256(dest.read_bytes()).hexdigest() == fixture["PINS"]["into-stock"]
        grant = "shared"
    origin = "absent" if prior is None else "existing"
    return f"{kind} {src_id} {identity(dest)} {dest.stat().st_nlink} {origin} {grant} {dest.stat().st_size}"


def check(shell, root):
    shell = str(Path(shell).resolve())
    sql = "pragma page_size=512;pragma auto_vacuum=none;pragma journal_mode=delete;"
    sql += fixture["DDL"] + fixture["ROWS"] + "select sqlite_source_id();"
    result = subprocess.check_output([shell, "-init", "/dev/null", "-bail", root/"seed", sql], text=True)
    assert result.strip().endswith("555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76")
    data = (root/"seed").read_bytes()
    assert sha256(data).hexdigest() == fixture["PINS"]["source"]
    cases = ["absent", "empty", "linked", "busy", "busy-empty", "transaction"]
    events = [observe(shell, root / k, k, data) for k in cases]
    (root / "events").write_text("\n".join(events) + "\n")
    subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                    "--run", HERE/"IntoProtocol.lean", root], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
