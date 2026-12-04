"""CLI execution and streaming access to the bytes in a BinaryView."""

from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from .schema import LAYOUT, PARSE_TREE

SETTING = "silmaril.parserPath"
LEGACY_SETTING = "silmaril.elfStagedPath"


def _find(program, setting, env, configured, binary):
    chosen = configured or os.environ.get(env)
    if chosen:
        candidate = shutil.which(str(Path(chosen).expanduser()))
        if candidate:
            return Path(candidate).absolute()
        raise ValueError(f"{program} is missing or not executable: {chosen}")
    roots = [Path.cwd(), Path(__file__).resolve().parent]
    if binary:
        roots.append(Path(binary).expanduser().resolve().parent)
    for root in roots:
        for directory in (root, *root.parents):
            candidate = directory / ".lake" / "build" / "bin" / program
            if candidate.is_file() and os.access(candidate, os.X_OK):
                return candidate
    candidate = shutil.which(program)
    if candidate:
        return Path(candidate).absolute()
    raise FileNotFoundError(f"Build {program} and set {setting} or {env}")


def find_elf_staged(configured="", binary=None):
    return _find("elf-staged", LEGACY_SETTING, "SILMARIL_ELF_STAGED", configured, binary)


def find_parser(configured="", binary=None):
    return _find("silmaril-parse", SETTING, "SILMARIL_PARSER", configured, binary)


def _run(binary, executable, arguments, schema):
    proc = subprocess.run(
        [str(executable), *arguments, str(Path(binary).resolve())],
        capture_output=True, encoding="utf-8", timeout=120, check=False,
    )
    if proc.returncode:
        raise ValueError(proc.stderr.strip() or f"{Path(executable).name} exited with status {proc.returncode}")
    data = json.loads(proc.stdout)
    if not isinstance(data, dict) or data.get("schema") != schema:
        raise ValueError(f"Expected a {schema} response")
    return data


def run_layout(binary, executable):
    return _run(binary, executable, ["layout", "--json"], LAYOUT)


def run_parser(binary, executable, *, format="auto"):
    return _run(binary, executable, ["--format", format, "--json"], PARSE_TREE)


def run_file(binary, configured="", legacy="", *, origin=None):
    origin = origin or binary
    try:
        executable = find_parser(configured, origin)
    except FileNotFoundError as missing_parser:
        try:
            executable = find_elf_staged(legacy, origin)
        except FileNotFoundError:
            raise missing_parser from None
        return run_layout(binary, executable)
    return run_parser(binary, executable)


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
def _export_raw(raw, original):
    if raw is None:
        raise ValueError("The active BinaryView has no Raw backing")
    with tempfile.TemporaryDirectory(prefix="silmaril-") as directory:
        # Preserve the .eml hint while still exporting unsaved Raw edits.
        suffix = ".eml" if Path(original or "").suffix.lower() == ".eml" else ""
        path = Path(directory) / ("input" + suffix)
        with path.open("wb") as output:
            for chunk in raw_chunks(raw):
                output.write(chunk)
        yield path


def export_view(bv):
    """Export the current Raw bytes, including unsaved changes, to a private file."""
    return _export_raw(bv.file.raw, bv.file.original_filename)


def run_raw(raw, original, configured="", legacy="", *, format="auto"):
    with _export_raw(raw, original) as path:
        if format == "auto":
            data = run_file(path, configured, legacy, origin=original)
        else:
            data = run_parser(path, find_parser(configured, original), format=format)
    data["file"]["path"] = original or "Current Raw view"
    return data


def run_view(bv, configured="", legacy="", *, format="auto"):
    file = bv.file
    return run_raw(file.raw, file.original_filename, configured, legacy, format=format)
