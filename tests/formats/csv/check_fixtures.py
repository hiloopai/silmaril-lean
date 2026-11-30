"""Check pinned CSV fixtures in both directions with CPython's csv module."""

import csv
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[3]
MANIFEST = Path(__file__).with_name("fixtures.json")
DIALECT = {
    "quotechar": '"',
    "doublequote": True,
    "escapechar": None,
    "skipinitialspace": False,
    "strict": True,
}
LEAN_DRIVER = """\
module

meta import Silmaril.Formats.Csv.Utf8.Defs

open Silmaril.Formats.Csv

private meta def check (source target : System.FilePath) (expected : Rows)
    (separator : Option UInt8) : IO Unit := do
  let input ← IO.FS.readBinFile source
  let (read, write) ← match separator with
    | none => pure (decode, encode)
    | some byte =>
      match Utf8.Dialect.ofSeparator byte with
      | none => throw (IO.userError s!"invalid fixture separator for {source}")
      | some dialect => pure ((Utf8.decode · dialect), (Utf8.encode · dialect))
  unless read input.data.toList == some expected do
    throw (IO.userError s!"CSV decode mismatch for {source}")
  let some output := write expected
    | throw (IO.userError s!"CSV encode rejected {source}")
  IO.FS.writeBinFile target ⟨output.toArray⟩
"""


def digest(wire):
    return hashlib.sha256(wire).hexdigest()


def oracle_read(wire, delimiter):
    stream = io.StringIO(wire.decode("utf-8"), newline="")
    return list(csv.reader(stream, delimiter=delimiter, **DIALECT))


def oracle_write(rows, delimiter):
    stream = io.StringIO(newline="")
    writer = csv.writer(
        stream, delimiter=delimiter, **DIALECT, lineterminator="\r\n", quoting=csv.QUOTE_ALL
    )
    writer.writerows(rows)
    return stream.getvalue().encode("utf-8")


def lean_rows(rows):
    return json.dumps([[list(field.encode("utf-8")) for field in row] for row in rows])


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    oracle = manifest["oracle"]
    require(
        platform.python_implementation() == oracle["implementation"]
        and platform.python_version() == oracle["version"],
        f"Use {oracle['implementation']} {oracle['version']} for the pinned oracle.",
    )

    with tempfile.TemporaryDirectory(prefix="silmaril-csv-") as scratch:
        folder = Path(scratch)
        commands = [LEAN_DRIVER]
        for fixture in manifest["fixtures"]:
            name = fixture["name"]
            rows = fixture["rows"]
            delimiter = fixture.get("separator", ",")
            separator = f"(some {ord(delimiter)})" if "separator" in fixture else "none"
            wire = bytes.fromhex(fixture["wire_hex"])
            canonical = oracle_write(rows, delimiter)
            require(digest(wire) == fixture["wire_sha256"], f"{name}: input hash mismatch")
            require(oracle_read(wire, delimiter) == rows, f"{name}: oracle input rows differ")
            require(digest(canonical) == fixture["writer_sha256"], f"{name}: writer hash mismatch")
            if fixture["source"] == "cpython-writer":
                require(wire == canonical, f"{name}: input differs from pinned oracle writer")
            source = folder / f"{name}.csv"
            target = folder / f"{name}.out.csv"
            source.write_bytes(wire)
            commands.append(
                f'#eval check {json.dumps(str(source))} {json.dumps(str(target))} '
                f'{lean_rows(rows)} {separator}'
            )

        driver = folder / "Fixtures.lean"
        driver.write_text("\n".join(commands) + "\n", encoding="utf-8")
        subprocess.run(
            [os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", driver],
            cwd=ROOT,
            check=True,
        )
        for fixture in manifest["fixtures"]:
            name = fixture["name"]
            delimiter = fixture.get("separator", ",")
            output = (folder / f"{name}.out.csv").read_bytes()
            require(output == oracle_write(fixture["rows"], delimiter), f"{name}: Lean and oracle writer bytes differ")
            require(oracle_read(output, delimiter) == fixture["rows"], f"{name}: oracle rejected Lean writer observation")
            print(f"PASS {name} {fixture['wire_sha256']}")


if __name__ == "__main__":
    main()
