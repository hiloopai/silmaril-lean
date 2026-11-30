"""Capture one compiler-preprocessed C translation unit and its input evidence."""

import bisect
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

from model import digest, write_json

MARKER = re.compile(rb'#\s+(\d+)\s+"((?:[^"\\]|\\.)*)"((?:\s+[1-4])*)\s*$')
SECTION = re.compile(rb"^/\*+ (Begin file|End of) ([\w./-]+) ")
CAPTURE = "silmaril/c-tu-capture/v1"
EPOCH = "1762128000"


def markers(data):
    """Yield physical lines, logical lines, file names and GNU marker flags."""
    for physical, row in enumerate(data.split(b"\n"), 1):
        if match := MARKER.fullmatch(row):
            line, path, flags = match.groups()
            path = re.sub(rb'\\(["\\])', rb"\1", path).decode()
            yield physical, int(line), path, flags.split()


def sections(data):
    stack = []
    changes = []
    for line, row in enumerate(data.split(b"\n"), 1):
        if match := SECTION.match(row):
            action, name = match.groups()
            if action == b"Begin file":
                stack.append(name.decode())
            elif stack and stack[-1] == name.decode():
                stack.pop()
            changes.append([line, stack[-1] if stack else None])
    return changes


class SourceMap:
    def __init__(self, data, manifest):
        self.markers = [(n, line, path) for n, line, path, _ in markers(data)]
        self.marker_lines = [n for n, _, _ in self.markers]
        self.sections = manifest.get("sections", [])
        self.section_lines = [n for n, _ in self.sections]
        self.main = manifest["source"]

    def locate(self, offset, line, column):
        index = bisect.bisect_left(self.marker_lines, line) - 1
        path, source_line = None, None
        if index >= 0:
            marker, logical, path = self.markers[index]
            source_line = logical + line - marker - 1
        result = {
            "offset": offset, "line": line, "column": column,
            "source": {"path": path, "line": source_line} if path is not None else None,
        }
        if path == self.main:
            index = bisect.bisect_right(self.section_lines, source_line) - 1
            if index >= 0 and self.sections[index][1] is not None:
                result["section"] = self.sections[index][1]
        return result


def macro_history(data):
    mapping = SourceMap(data, {"source": None})
    return [
        [mapping.locate(0, n, 1)["source"], row.decode(errors="replace")]
        for n, row in enumerate(data.split(b"\n"), 1)
        if row.startswith((b"#define ", b"#undef "))
    ]


def capture(source, output, *, compiler="clang-19", target="x86_64-linux-gnu",
            standard="gnu11", flags=(), parser_flags=(), amalgamation_sections=False):
    executable = shutil.which(compiler)
    if executable is None:
        raise ValueError(f"compiler not found: {compiler}")
    source = str(Path(source))
    raw = Path(source).read_bytes()
    env = {"PATH": os.environ["PATH"], "LC_ALL": "C", "SOURCE_DATE_EPOCH": EPOCH}
    arguments = [f"--target={target}", f"-std={standard}", *flags, "-x", "c"]

    def run(*args):
        return subprocess.run([executable, *args], env=env, check=True,
                              stdout=subprocess.PIPE).stdout

    preprocessed = run(*arguments, "-E", "--", source)
    source_macros = run(*arguments, "-E", "-dD", "--", source)
    final_macros = run(*arguments, "-E", "-dM", "--", source)
    files = {source: digest(raw)}
    for _, _, path, marker_flags in markers(preprocessed):
        if path not in files and b"1" in marker_flags and not path.startswith("<"):
            # Enter-file markers describe includes. Ordinary #line markers can be virtual.
            files[path] = digest(Path(path).read_bytes()) if Path(path).is_file() else None
    if Path(source).read_bytes() != raw:
        raise ValueError(f"source changed during capture: {source}")

    output = Path(output)
    output.mkdir(parents=True, exist_ok=False)
    (output / "translation-unit.i").write_bytes(preprocessed)
    (output / "macros.txt").write_bytes(final_macros)
    history = write_json(output / "macro-history.json", macro_history(source_macros))
    receipt = {
        "schema": CAPTURE,
        "source": source,
        "inputs": files,
        "preprocessedSha256": digest(preprocessed),
        "macroEnvironmentSha256": digest(final_macros),
        "macroHistorySha256": digest(history),
        "compiler": {
            "version": run("--version").decode().strip(),
            "executableSha256": digest(Path(executable).read_bytes()),
            "arguments": arguments,
            "target": run(*arguments, "-print-target-triple").decode().strip(),
            "standard": standard,
            "parserArguments": list(parser_flags),
            "sourceDateEpoch": EPOCH,
        },
        "sections": sections(raw) if amalgamation_sections else [],
    }
    write_json(output / "capture.json", receipt)


def read_capture(directory):
    directory = Path(directory)
    manifest = json.loads((directory / "capture.json").read_bytes())
    if manifest["schema"] != CAPTURE:
        raise ValueError("unsupported capture schema")
    data = (directory / "translation-unit.i").read_bytes()
    for contents, field in [
        (data, "preprocessedSha256"),
        ((directory / "macros.txt").read_bytes(), "macroEnvironmentSha256"),
        ((directory / "macro-history.json").read_bytes(), "macroHistorySha256"),
    ]:
        if digest(contents) != manifest[field]:
            raise ValueError(f"capture integrity check failed: {field}")
    return data, manifest
