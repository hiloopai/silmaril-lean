"""CLI execution and streaming access to the bytes in a BinaryView."""

from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from .schema import LAYOUT

SETTING = "silmaril.elfStagedPath"
BUILD_PATH = Path(".lake/build/bin/elf-staged")


def find_elf_staged(configured="", binary=None):
    chosen = configured or os.environ.get("SILMARIL_ELF_STAGED")
    if chosen:
        candidate = shutil.which(str(Path(chosen).expanduser()))
        if candidate:
            return Path(candidate).resolve()
        raise ValueError(f"elf-staged is missing or not executable: {chosen}")
    roots = [Path.cwd(), Path(__file__).resolve().parent]
    if binary:
        roots.append(Path(binary).expanduser().resolve().parent)
    for root in roots:
        for directory in (root, *root.parents):
            candidate = directory / BUILD_PATH
            if candidate.is_file() and os.access(candidate, os.X_OK):
                return candidate
    candidate = shutil.which("elf-staged")
    if candidate:
        return Path(candidate).resolve()
    raise ValueError(f"Build elf-staged and set {SETTING} or SILMARIL_ELF_STAGED")


def run_layout(binary, executable):
    proc = subprocess.run(
        [str(executable), "layout", "--json", str(Path(binary).resolve())],
        capture_output=True, encoding="utf-8", timeout=120, check=False,
    )
    if proc.returncode:
        raise ValueError(proc.stderr.strip() or f"elf-staged exited with status {proc.returncode}")
    data = json.loads(proc.stdout)
    if not isinstance(data, dict) or data.get("schema") != LAYOUT:
        raise ValueError("Expected a silmaril.elf-staged.layout.v1 response")
    return data


def raw_chunks(raw):
    start, size = raw.start, raw.length
    for offset in range(0, size, 1024 * 1024):
        length = min(1024 * 1024, size - offset)
        chunk = raw.read(start + offset, length)
        if len(chunk) != length:
            raise ValueError(f"Could not read Raw bytes at file offset {offset:#x}")
        yield chunk


def validate_input(raw, artifact):
    size = raw.length
    if size != artifact.size:
        raise ValueError(f"Sidecar describes {artifact.size} bytes but Raw contains {size} bytes")
    if artifact.sha256:
        digest = sha256()
        for chunk in raw_chunks(raw):
            digest.update(chunk)
        if digest.hexdigest() != artifact.sha256:
            raise ValueError("Sidecar SHA-256 differs from the current Raw bytes")


@contextmanager
def export_view(bv):
    """Export the current Raw bytes, including unsaved changes, to a private file."""
    raw = bv.file.raw
    if raw is None:
        raise ValueError("The active BinaryView has no Raw backing")
    with tempfile.TemporaryDirectory(prefix="silmaril-") as directory:
        path = Path(directory) / "input.elf"
        with path.open("wb") as output:
            for chunk in raw_chunks(raw):
                output.write(chunk)
        yield path


def run_view(bv, configured=""):
    original = bv.file.original_filename
    executable = find_elf_staged(configured, original)
    with export_view(bv) as path:
        data = run_layout(path, executable)
    data["file"]["path"] = original or "Current Raw view"
    return data
