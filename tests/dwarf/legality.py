"""Compare checked destinations with readelf on the linked info.sh fixtures."""

import difflib
import os
from pathlib import Path
import re
import subprocess
import sys

DOMAINS = {".debug_info": "info", ".debug_types": "types", ".debug_info.dwo": "dwo"}
ATTRS = {"sibling": 1, "import": 0x18, "type": 0x49, "signature": 0x69}


def run(*cmd):
    return subprocess.check_output(cmd, text=True, env={**os.environ, "LC_ALL": "C"})


def units(directory):
    for path in (directory / "exe", directory / "both.dwo"):
        if path.exists():
            parts = re.split(r"Contents of the (\S+) section:", run("readelf", "-wN", "-wi", path))
            for name, text in zip(parts[1::2], parts[2::2]):
                if name in DOMAINS:
                    cu = re.split(r"(?:Compilation|Type) Unit @ offset (\w+):", text)
                    for pos, body in zip(cu[1::2], cu[2::2]):
                        yield DOMAINS[name], int(pos, 0), body


def reference(directory):
    all_units = list(units(directory))
    primary = {}
    for domain, start, text in all_units:
        sig = re.search(r"Signature:\s+(\w+)", text)
        if sig:
            key = int(sig[1], 0)
            if key in primary:
                raise ValueError("ambiguous signature")
            offset = re.search(r"Type Offset:\s+(\w+)", text)
            primary[key] = domain, start + int(offset[1], 0)

    rows = []
    for domain, _, text in all_units:
        parts = re.split(r"<(\d+)><([0-9a-f]+)>: Abbrev Number:", text)
        entries = [(int(depth), int(pos, 16), attrs)
                   for depth, pos, attrs in zip(parts[1::3], parts[2::3], parts[3::3])]
        for i, (depth, pos, attrs) in enumerate(entries):
            for name, val in re.findall(r"DW_AT_(\w+)\s*:\s*([^\n]*)", attrs):
                if name not in ATTRS:
                    continue
                if val.startswith("signature:"):
                    target, dest = primary[int(val.split()[1], 0)]
                else:
                    # readelf prints ref8 offsets without angle brackets.
                    offset = re.fullmatch(r"<(0x[0-9a-f]+)>|(0x[0-9a-f]+)", val.strip())
                    if offset is None:
                        raise ValueError(f"unknown {name} reference {val}")
                    target, dest = domain, int(offset[1] or offset[2], 16)
                if name == "sibling":
                    level, first = next((d, j) for d, j, _ in entries[i + 1:] if d <= depth)
                    if level != depth or first != dest:
                        raise ValueError("sibling differs from first following record at this depth")
                rows.append(f"{domain} {pos} {ATTRS[name]} {target} {dest}")
    return sorted(rows)


def main(path):
    directory = Path(path)
    rows = reference(directory)
    actual = sorted(run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                        "--run", "examples/dwarf/Legality.lean", path).splitlines())
    if rows != actual:
        raise SystemExit("\n".join(difflib.unified_diff(rows, actual, "readelf", "Lean")))
    siblings = sum(row.split()[2] == "1" for row in rows)
    if not rows or (directory.name.endswith("-types") and not siblings):
        raise ValueError("missing reference coverage")
    print(f"{directory.name} legality: {len(rows)} destinations, {siblings} siblings")


if __name__ == "__main__":
    main(*sys.argv[1:])
