"""Check native mixed V5 output with pinned PyArrow and independent IPC bytes."""

import json
from pathlib import Path
import runpy
import subprocess
import tempfile

import pyarrow as pa


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
INPUT_DIR = HERE.parent / "arrow-recursive-boolean-batch-oracle"
MIXED = runpy.run_path(str(INPUT_DIR / "check.py"))
WRITER = runpy.run_path(str(HERE.parent / "arrow-recursive-batch-writer-oracle/check.py"))
require, fingerprint, columns, check_record, eos = (
    WRITER[key] for key in ("require", "fingerprint", "columns", "check_record", "eos")
)
metadata, read_record, fields_from_original = (
    MIXED[key] for key in ("metadata", "read_record", "fields_from_original")
)


def produce():
    sources = MIXED["produce"]()
    pins = json.loads((INPUT_DIR / "fixtures.json").read_text(encoding="utf-8"))
    require(pa.__version__ == pins["pyarrow"], "PyArrow pin differs")
    require({name: fingerprint(data) for name, data in sources.items()} == pins["genuine_ipc"],
            "predecessor input pins differ")

    first = pa.ipc.open_stream(sources["mixed"]).read_next_batch()
    shape = first.column(1)
    items = shape.field(0).to_pylist()
    active = shape.field(1).to_pylist()
    hidden = [index for index, valid in enumerate(shape.is_valid().to_pylist()) if not valid]
    for index in hidden:
        items[index] = [{"bit": True, "value": -17}]
        active[index] = True
    nested = pa.StructArray.from_arrays([pa.array(items, type=shape.type[0].type), pa.array(active)],
                                       fields=list(shape.type), mask=shape.is_null())
    batch = pa.record_batch([first.column(0), nested, first.column(2)], schema=first.schema)
    sink = pa.BufferOutputStream()
    with pa.ipc.new_stream(sink, first.schema) as writer:
        writer.write_batch(batch)
    source = sink.getvalue().to_pybytes()
    physical = pa.ipc.open_stream(source).read_next_batch().column(1)
    for index in hidden:
        require(not physical[index].is_valid and physical.field(1)[index].as_py() is True
                and physical.field(0)[index].as_py() == [{"bit": True, "value": -17}],
                "hidden source values were not serialized")
    sources["hidden"] = source
    return sources


def compare(sources, scratch):
    for label, data in sources.items():
        (scratch / f"{label}.arrow").write_bytes(data)
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                    "--run", str(HERE / "Emit.lean"), str(scratch), *sources], cwd=ROOT, check=True)
    outputs = {}
    for label, source in sources.items():
        data = (scratch / f"{label}.lean.arrow").read_bytes()
        old, new = pa.ipc.open_stream(source), pa.ipc.open_stream(data)
        require(old.schema.equals(new.schema), f"{label}: declared schema differs")
        # Inspect original type union tags and field attributes independently.
        original = [field for field, _ in fields_from_original(source, old.schema)]
        emitted = [field for field, _ in fields_from_original(data, new.schema)]
        require(original == emitted, f"{label}: wire field declaration differs")
        _, schema_end = metadata(data)
        cursor, records = schema_end, []
        for expected, actual in zip(old, new, strict=True):
            record = read_record(data, cursor)
            require(record.rows == expected.num_rows == actual.num_rows, f"{label}: batch count differs")
            expected_columns = columns(pa, expected)
            require(columns(pa, actual) == expected_columns, f"{label}: positional observations differ")
            check_record(pa, old.schema, record, expected_columns)
            records.append({"start": cursor, "end": record.end, "metadata": len(record.metadata),
                            "body": len(record.body), "rows": record.rows})
            cursor = record.end
        require(data[cursor:] == eos, f"{label}: EOS is missing or has trailing bytes")
        outputs[label] = {**fingerprint(data), "schema_end": schema_end, "records": records, "eos": cursor}
        print(f"{label}: batch counts {[record['rows'] for record in records]}, EOS at {cursor}")
    return outputs


def main():
    pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
    sources = produce()
    require(fingerprint(sources["hidden"]) == pins["hidden_pyarrow_ipc"], "hidden input pin differs")
    with tempfile.TemporaryDirectory() as directory:
        require(compare(sources, Path(directory)) == pins["lean_ipc"], "native IPC pins differ")


if __name__ == "__main__":
    main()
