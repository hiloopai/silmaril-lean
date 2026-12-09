"""Read actual Lean-emitted modern TIMESTAMP DELTA_BINARY_PACKED files."""

from hashlib import sha256
from importlib.metadata import version
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

import pyarrow as pa
from thrift.Thrift import TType

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SCALAR = runpy.run_path(str(HERE.parent / "parquet-int64-delta-writer/check.py"))
PINS = {
    "ms-local-required": "864bafbb7bd3071f9d63e00209970877c1f82c9b58a61accab9bf643cd206246",
    "ms-utc-optional": "62a09af8dfe6e9c0e301bed75fcce83af6322d3adf805464367488f567378316",
    "us-local-optional": "7f7a875c81bbc571b09477f9c60003e8c2c1a3cd1ee7c4354477dffd680b9a99",
    "us-utc-required": "1916d7732069d81b8d3655582eaf720eaa6c0741ed9d71b82de85cd5e75d74b8",
    "ns-local-required": "9ff4c012246caef3b40f94378eb3970445034f89bc6f3b3b5b9116f9e874d7ae",
    "ns-utc-optional": "98ca667c813af8343e9ba9995a0951c6d9aa4d9c3c7ef8c3e2c6c4a354d771d1",
    "us-local-all-null": "dc67694c75bb26be9a3a791b4b54e3940924c65c9a8724bc73eed1241480e6fd",
}


def inspect(wire, unit, zone, nullable, ticks):
    field = pa.field("ticks", pa.timestamp(unit, zone), nullable=nullable)
    footer, group, column, header, levels, packed = SCALAR["inspect"](wire, field, ticks)
    assert wire[:4] == wire[-4:] == b"PAR1"
    assert footer[3] == group[3] == column[5] == (TType.I64, len(ticks))
    assert column[6] == column[7] == group[2]
    assert column[9] == (TType.I64, 4) and not (set(column) & {10, 11, 12})
    assert set(header) == {1, 2, 3, 5}
    if nullable:
        assert len(levels) == 4 + 2 * len(ticks)
        assert levels[4:] == b"".join(bytes([2, value is not None]) for value in ticks)
    else:
        assert not levels
    values = [value for value in ticks if value is not None]
    assert SCALAR["DELTA"]["decode_delta"](packed, len(values)) == (values, set())
    _, leaf = SCALAR["THRIFT"]["list_field"](footer, 2)
    if unit == "ns":
        assert 6 not in leaf
    else:
        assert leaf[6] == (TType.I32, {"ms": 9, "us": 10}[unit])


def main():
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    assert version("thrift") == "0.25.0"
    cases = SCALAR["cases"]()
    cases["us-local-all-null"] = cases["us-local-optional"]
    cases["us-local-optional"] = ("us", None, True, [-777, None, 12, -2])
    with tempfile.TemporaryDirectory(prefix="parquet-timestamp-delta-writer-") as temp:
        inputs = []
        for name, (unit, zone, nullable, ticks) in cases.items():
            path = Path(temp) / name
            words = ",".join("null" if value is None else str(value) for value in ticks)
            path.write_text("\n".join([unit, "utc" if zone else "local",
                                       "optional" if nullable else "required", words]))
            inputs.append(str(path))
        subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
                        "-DwarningAsError=true", "--run", str(HERE / "Emit.lean"), *inputs],
                       cwd=ROOT, check=True)
        for name, case in cases.items():
            wire = (Path(temp) / f"{name}.parquet").read_bytes()
            inspect(wire, *case)
            digest = sha256(wire).hexdigest()
            assert digest == PINS[name]
            print(f"{name}: {len(wire)} whole-file bytes, SHA-256 {digest}, PyArrow and Thrift passed")


if __name__ == "__main__":
    main()
