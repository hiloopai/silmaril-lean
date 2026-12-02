"""Read Lean-emitted GZIP PLAIN V1 TIMESTAMP using PyArrow, Thrift and zlib."""

from hashlib import sha256
from importlib.metadata import version
import json
import os
from pathlib import Path
import platform
import runpy
import subprocess
import tempfile

import pyarrow as pa

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = HERE.parent / "arrow-timestamp-ordered-to-parquet-oracle"
ORDERED = runpy.run_path(str(BASE / "check.py"))


def digest(data):
    return sha256(data).hexdigest()


def main():
    assert platform.python_implementation() == "CPython" and platform.python_version() == "3.13.5"
    assert pa.__version__ == "26.0.1" and version("thrift") == "0.25.0"
    pins = json.loads((HERE / "fixtures.json").read_text())
    baseline = ORDERED["fixtures"]()
    assert {name: digest(wire) for name, wire in baseline.items()} == json.loads(
        (BASE / "fixtures.json").read_text())
    wires = {name: baseline[name] for name in ("native_ordered", "native_reordered", "native_schema_only")}
    wires["native_repeated"] = ORDERED["produce"](
        ORDERED["FIELDS"], [[[None, -42] * 32, [-(2**63)] * 64, [-1] * 64]])
    assert digest(wires["native_repeated"]) == pins["native_repeated_arrow"]
    with tempfile.TemporaryDirectory(prefix="arrow-timestamp-ordered-gzip-") as folder:
        output = Path(folder)
        for name, wire in wires.items():
            (output / f"{name}.arrow").write_bytes(wire)
        subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
                        "-DwarningAsError=true", "--run", str(HERE / "Emit.lean"), str(output), *wires],
                       cwd=ROOT, check=True)
        assert {path.stem for path in output.glob("*.parquet")} == wires.keys()
        hashes = {}
        for name, wire in wires.items():
            parquet = (output / f"{name}.parquet").read_bytes()
            groups = ORDERED["inspect"](wire, parquet, codec=2, require_shrink=name == "native_repeated")
            hashes[name] = digest(parquet)
            print(f"{name}: exact GZIP PLAIN V1 headers, extents, schema and signed ticks, groups {groups}")
        assert hashes == pins["parquet"], hashes
        print("Verified at least one GZIP member smaller than its expanded body")


if __name__ == "__main__":
    main()
