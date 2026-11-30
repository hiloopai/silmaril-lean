"""Compare strict mixed IPC with original PyArrow Parquet groups and wire bytes."""

from importlib.metadata import version
import json
from pathlib import Path
import platform
import runpy
import tempfile

import pyarrow as pa
import pyarrow.parquet as pq


HERE = Path(__file__).resolve().parent
EVENTS_DIR = HERE.parent / "parquet-recursive-mixed-events-oracle"
EVENTS = runpy.run_path(str(EVENTS_DIR / "check.py"))
SIGNED = runpy.run_path(str(HERE.parent / "parquet-recursive-tree-to-ipc-oracle/check.py"))
IPC = runpy.run_path(str(HERE.parent / "arrow-recursive-boolean-stream-writer-oracle/check.py"))
ROWS, V2, lst = (EVENTS[key] for key in ("ROWS", "V2", "lst"))
fingerprints = EVENTS["NATIVE"]["fingerprints"]
metadata, read_record, fields_from_original, columns, check_record, eos = (
    IPC[key] for key in ("metadata", "read_record", "fields_from_original", "columns", "check_record", "eos")
)
positional = SIGNED["IPC"]["positional"]

LEAN = (SIGNED["LEAN"]
        .replace("Tree.Rows.Events.ToIpc.Defs", "Tree.Mixed.Rows.Events.ToIpc.Defs")
        .replace("open RecursiveSchema.Tree", "open RecursiveSchema.Tree.Mixed")
        .replace("(Field)", "(Field LogicalKind)")
        .replace("(Signature declarations eraseBatch)", "(declarations eraseBatch)\nopen RecursiveSchema.Tree.Mixed.Rows.Events (Signature)")
        .replace("× Field)", "× Field LogicalKind)")
        .replace("| full | reverse | first | empty", "| full | reverse | first | duplicate | empty")
        .replace("  | .empty =>", "  | .duplicate => .ofArray ((List.finRange source.width).reverse ++\n"
                 "      (List.finRange source.width).reverse.take 1).toArray\n  | .empty =>")
        .replace(".full, .reverse, .first, .empty]", ".full, .reverse, .first, .duplicate, .empty]")
        .replace("Stream.Events.read {}", "Stream.Events.readFor LogicalKind {}")
        .replace("Stream.read {}", "Stream.readFor LogicalKind {}"))


def views(schema):
    full = list(range(len(schema)))
    views = {"full": full, "reverse": full[::-1], "first": full[:1],
             "duplicate": full[::-1] + full[-1:], "empty": []}
    for name, indices in views.items():
        yield name, pa.schema([schema[i] for i in indices])


def declaration(schema):
    return lst(f'(some {json.dumps(field.name)}, {EVENTS["declared_field"](field)})' for field in schema)


def observations(schema, groups):
    return lst(ROWS["observation_term"](rows, schema) for rows in groups)


def inspect_ipc(wire, schema, groups):
    reader = pa.ipc.open_stream(wire)
    assert reader.schema.equals(schema, check_metadata=True)
    fields_from_original(wire, schema)
    _, cursor = metadata(wire)
    count = 0
    for rows, batch in zip(groups, reader, strict=True):
        record = read_record(wire, cursor)
        assert record.rows == batch.num_rows == len(rows)
        expected = [[positional(field.type, row[field.name]) for row in rows] for field in schema]
        assert columns(pa, batch) == expected
        check_record(pa, schema, record, expected)
        cursor = record.end
        count += 1
    assert count == len(groups) and wire[cursor:] == eos and cursor + 8 == len(wire)


def verify(folder):
    leaf_pins = json.loads((ROWS["LEAF_DIR"] / "fixtures.json").read_text(encoding="utf-8"))
    producer = leaf_pins["producer"]
    assert platform.python_implementation() == "CPython" and platform.python_version() == producer["cpython"]
    assert pa.__version__ == producer["pyarrow"] and version("thrift") == producer["thrift"]
    schema, accepted, expected_groups, failures, rejected = EVENTS["fixtures"]()
    event_pins = json.loads((EVENTS_DIR / "fixtures.json").read_text(encoding="utf-8"))
    assert fingerprints({"schema_only": accepted["schema_only"]}) == event_pins["genuine_parquet"]
    assert fingerprints({"physical_zero_group": accepted["physical_zero_group"]}) == event_pins["authored_parquet"]

    lines, expected = [LEAN], {}
    group_count = 0
    for label, wire in accepted.items():
        (folder / f"{label}.parquet").write_bytes(wire)
        source = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
        assert source.schema_arrow.equals(schema, check_metadata=True)
        groups = [source.read_row_group(i).to_pylist() for i in range(source.num_row_groups)]
        assert groups == expected_groups[label]
        group_count += len(groups)
        for view, selected in views(schema):
            lines.append(f'  checkIpc folder "{label}" .{view} "{view}" '
                         f'{declaration(selected)} {observations(selected, groups)}')
            expected[f"{label}_{view}"] = selected, groups

    for label, (wire, cause) in failures.items():
        (folder / f"{label}.parquet").write_bytes(wire)
        source = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
        prefix = [source.read_row_group(0).to_pylist()]
        assert source.num_row_groups == 2 and prefix == expected_groups["v1"][:1]
        for view, selected in views(schema):
            lines.append(f'  sourceFailure (← load folder "{label}") .{view} {observations(selected, prefix)} '
                         f'(.group 1 {cause})')

    (folder / "unsupported_double.parquet").write_bytes(rejected)
    lines.extend([
        '  openFailure (← load folder "unsupported_double") (.original (.physical ⟨2, ["counter"]⟩ .double))',
        '  writerFailure (← load folder "physical_zero_group") .full { schema.ipc.batches := 2 } (.batchLimit 3 2)',
        '  writerFailure (← load folder "physical_zero_group") .empty { schema.ipc.batches := 2 } (.batchLimit 3 2)',
        '  writerFailure (← load folder "v2") .empty { schema.ipc.rows := 0 } (.batch 0 (.ipc (.limit .rows)))',
        '  writerFailure (← load folder "v2") .duplicate { schema.depth := 0 } (.schema (.depth 0))',
        '  writerFailure (← load folder "v2") .first { slots := 0 } (.batch 0 (.slots 0))',
        '  writerFailure (← load folder "v2") .reverse { schema.ipc.bodyBytes := 0 } (.batch 0 (.ipc (.limit .bodyBytes)))',
    ])
    V2["run_lean"](folder, "MixedTreeToIpc.lean", lines)

    emitted = {}
    for name, (selected, groups) in expected.items():
        wire = (folder / f"{name}.arrow").read_bytes()
        inspect_ipc(wire, selected, groups)
        emitted[name] = wire
    for view, _ in views(schema):
        assert emitted[f"v1_{view}"] == emitted[f"v2_{view}"]
    print(f"Checked {len(accepted)} carriers, {group_count} original groups, {len(emitted)} strict IPC streams, "
          "three source and six target controls")
    return {"emitted_ipc": fingerprints(emitted)}


def main():
    pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as scratch:
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
