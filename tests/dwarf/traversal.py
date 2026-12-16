"""Compare complete Info and abbreviation boundaries on the fixtures from info.sh."""

import difflib
import os
from pathlib import Path
import re
import subprocess
import sys


def run(*cmd):
    return subprocess.check_output(cmd, text=True, env={**os.environ, "LC_ALL": "C"})


def reference(obj, directory, domain):
    abbr = run("readelf", "-wN", "-wa", obj)
    starts = [int(x, 0) for x in re.findall(r"Number TAG \((\w+)\)", abbr)]
    if not starts or starts[0] != 0:
        raise ValueError("missing abbreviation starts")
    stops = starts[1:] + [(directory / "abbrev").stat().st_size]
    rows = [f"A {i} {j}" for i, j in zip(starts, stops)]

    # Keep logical sections separate even when both have a unit at zero.
    section = {"info": ".debug_info", "types": ".debug_types", "dwo": ".debug_info.dwo"}[domain]
    parts = re.split(r"Contents of the (\S+) section:", run("readelf", "-wN", "-wi", obj))
    (text,) = [body for key, body in zip(parts[1::2], parts[2::2]) if key == section]
    units = re.split(r"(?:Compilation|Type) Unit @ offset (\w+):", text)
    if len(units) == 1:
        raise ValueError("no units")
    for offset, body in zip(units[1::2], units[2::2]):
        start = int(offset, 0)
        length, bits = re.search(r"Length:\s+(\w+) \((32|64)-bit\)", body).groups()
        stop = start + (4 if bits == "32" else 12) + int(length, 0)
        table = int(re.search(r"Abbrev Offset:\s+(\w+)", body)[1], 0)
        positions = re.findall(r"<\d+><([0-9a-f]+)>: Abbrev Number: (\d+)", body)
        events = [(int(i, 16), int(code)) for i, code in positions]
        rows.append(f"H {start} {events[0][0]} {stop} {table}")
        ends = [i for i, _ in events[1:]] + [stop]
        rows.extend(f"D {i} {j} {code}" for (i, code), j in zip(events, ends))
    return rows


def main(obj, path, domain):
    rows = reference(obj, Path(path), domain)
    actual = run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                 "--run", "examples/dwarf/Traversal.lean", path, domain).splitlines()
    if actual != rows:
        raise SystemExit("\n".join(difflib.unified_diff(rows, actual, "readelf", "Lean")))
    name = Path(obj).parent.name
    counts = [sum(row.startswith(key) for row in rows) for key in ("A", "H", "D")]
    print(f"{name} {domain}: {counts[0]} tables, {counts[1]} headers, {counts[2]} DIEs with nulls")


if __name__ == "__main__":
    main(*sys.argv[1:])
