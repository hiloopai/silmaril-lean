"""Compare checked Physical Tree conversion with pinned PyArrow and IPC wire."""

import argparse
import json
from pathlib import Path
import runpy
import tempfile

import pyarrow as pa
import pyarrow.parquet as pq


HERE = Path(__file__).resolve().parent
EVENTS_DIR = HERE.parent / "parquet-recursive-physical-events-oracle"
EVENTS = runpy.run_path(str(EVENTS_DIR / "check.py"))
WRITER = runpy.run_path(str(HERE.parent / "arrow-recursive-binary-writer-oracle/check.py"))
SCHEMA = WRITER["SCHEMA"]
metadata, read_record, EOS = (WRITER[key] for key in ("metadata", "read_record", "EOS"))
cell_term = WRITER["SOURCE"]["cell_term"]
lst = EVENTS["lst"]
VIEWS = EVENTS["VIEWS"]

LEAN = """
module

public meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Defs

open Silmaril Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Arrow.RecursiveSchema.Binary
open RecursiveSchema.Tree.Physical.Rows.Events (Signature)
open RecursiveSchema.Tree.Physical.Rows.Events.ToIpc (convert)

set_option maxRecDepth 8192

private meta def load (folder : System.FilePath) (label : String) : IO Bytes :=
  return ⟨← IO.FS.readBinFile (folder / (label ++ ".parquet"))⟩

private meta def select (name : String) (source : Signature) : Scan.Projection source :=
  let indices := List.finRange source.width
  match name with
  | "reverse" => .ofArray indices.reverse.toArray
  | "repeat" => .ofArray (indices.drop 1 ++ indices).toArray
  | "tag" => .ofArray (indices.drop 1).toArray
  | "empty" => .ofArray #[]
  | _ => .id source

private meta def sameBatches (left right : List Rows.Observation) : Bool :=
  left.map (·.rowCount) == right.map (·.rowCount) && left.map (·.rows) == right.map (·.rows)

private meta def write (folder : System.FilePath) (label view : String) (schema : Schema)
    (wanted : List Rows.Observation) : IO Unit := do
  let wire ← match convert {} {} {} (← load folder label) (select view) with
    | .error cause => throw (IO.userError (reprStr cause))
    | .ok wire => pure wire
  let .ok checked := Stream.read {} wire | throw (IO.userError "strict native readback failed")
  unless checked.schema.fields == schema.fields do
    throw (IO.userError s!"unexpected native schema for {label}/{view}")
  let actual := checked.batches.map Arrow.RecursiveSchema.Stream.Completed.observed
  unless sameBatches actual wanted do
    throw (IO.userError s!"unexpected native observations for {label}/{view}")
  IO.FS.writeBinFile (folder / (label ++ "_" ++ view ++ ".arrows")) wire.toByteArray

private meta def sourceFailure (input : Bytes) (view : String) (wanted : List Rows.Observation)
    (cause : RecursiveSchema.Tree.Physical.Rows.Events.Error) : IO Unit := do
  let .error (.readError actual completedBatches) :=
      convert {} {} { schema.ipc.batches := 0, schema.ipc.bodyBytes := 0 } input (select view) |
    throw (IO.userError "expected the first source error ahead of target limits")
  unless actual = cause ∧ sameBatches completedBatches wanted = true do
    throw (IO.userError s!"wrong original error or prefix for {view}: {repr actual}")

private meta def openFailure (input : Bytes) : IO Unit := do
  let .error (.openError cause) := convert {} {} { schema.ipc.batches := 0 } input (select "empty") |
    throw (IO.userError "expected the original open error")
  unless cause = .openError (.original (.snapshot (.invalidMetadata .schema))) do
    throw (IO.userError (reprStr cause))

private meta def writerFailure (input : Bytes) (view : String) (limits : Stream.Limits)
    (wanted : Stream.Writer.Error) : IO Unit := do
  let .error (.writer actual) := convert {} {} limits input (select view) |
    throw (IO.userError "expected the target refusal")
  unless actual = wanted do throw (IO.userError s!"expected {repr wanted}, got {repr actual}")

public meta def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def observations(groups, fields):
    return lst(f"⟨{len(rows)}, {lst(lst(cell_term(field.type, row[field.name]) for field in fields) for row in rows)}⟩"
               for rows in groups)


def inspect_ipc(wire, fields, groups):
    schema_bytes, cursor = metadata(wire)
    original = SCHEMA["original_fields"](schema_bytes, *SCHEMA["root_vector"](schema_bytes), (4, 6, 12, 13))
    assert [item[0] for item in original] == [SCHEMA["pyarrow_field"](field) for field in fields]
    binary_nodes = 0
    with pa.ipc.open_stream(wire) as reader:
        assert reader.schema.equals(pa.schema(fields), check_metadata=True)
        for rows, batch in zip(groups, reader, strict=True):
            record = read_record(wire, cursor)
            assert record.rows == batch.num_rows == len(rows)
            for index, field in enumerate(fields):
                assert batch.column(index).to_pylist() == [row[field.name] for row in rows]
            binary_nodes += WRITER["inspect"](record, rows, fields)
            cursor = record.end
    assert wire[cursor:] == EOS and cursor + 8 == len(wire)
    return binary_nodes


def verify(folder):
    source_pins = json.loads((EVENTS_DIR / "fixtures.json").read_text(encoding="utf-8"))
    assert EVENTS["verify"](folder) == source_pins
    sources = {name: (folder / f"{name}.parquet").read_bytes()
               for name in ("v1", "v2", "schema_only", "physical_zero_group", "late_topology", "late_crc")}

    code, targets, aligned_groups = [LEAN], {}, {}
    for label in ("v1", "v2", "schema_only", "physical_zero_group"):
        source = pq.ParquetFile(pa.BufferReader(sources[label]), page_checksum_verification=True)
        schema = source.schema_arrow
        groups = [source.read_row_group(index).to_pylist() for index in range(source.num_row_groups)]
        aligned_groups[label] = [len(rows) for rows in groups]
        for view, indices in VIEWS.items():
            fields = [schema[index] for index in indices]
            declaration = lst(map(EVENTS["field_term"], fields))
            code.append(f'  write folder "{label}" "{view}" ⟨{declaration}⟩ {observations(groups, fields)}')
            targets[f"{label}_{view}"] = fields, groups
        if label == "v1":
            original_schema, original_groups = schema, groups

    inspect = EVENTS["BINARY"]["inspect"]
    original = {v: inspect(sources[f"v{v}"], original_schema, original_groups, v) for v in (1, 2)}
    topology, topology_cause = EVENTS["ROWS"]["topology_control"](sources["v1"], original_groups[1], original[1])
    crc, crc_cause = EVENTS["PROFILE"]["crc_control"](sources["v2"], original[2], 2, 2)
    assert topology == sources["late_topology"] and crc == sources["late_crc"]
    for label, cause in (("late_topology", topology_cause), ("late_crc", f"(.leaf 1 {crc_cause})")):
        source = pq.ParquetFile(pa.BufferReader(sources[label]), page_checksum_verification=True)
        prefix = [source.read_row_group(0).to_pylist()]
        assert prefix == original_groups[:1]
        for view, indices in VIEWS.items():
            fields = [original_schema[index] for index in indices]
            code.append(f'  sourceFailure (← load folder "{label}") "{view}" {observations(prefix, fields)} '
                        f'(.group 1 {cause})')
    code.extend([
        '  openFailure (← load folder "duplicate_path")',
        '  writerFailure (← load folder "physical_zero_group") "full" { schema.ipc.batches := 2 } (.batchLimit 3 2)',
        '  writerFailure (← load folder "physical_zero_group") "empty" { schema.ipc.batches := 2 } (.batchLimit 3 2)',
        '  writerFailure (← load folder "v2") "empty" { schema.ipc.rows := 0 } (.batch 0 (.ipc (.limit .rows)))',
    ])
    EVENTS["V2"]["run_lean"](folder, "PhysicalTreeToIpc.lean", code)

    emitted, binary_nodes = {}, 0
    for label, (fields, groups) in targets.items():
        wire = (folder / f"{label}.arrows").read_bytes()
        binary_nodes += inspect_ipc(wire, fields, groups)
        emitted[label] = wire
    for view in VIEWS:
        assert emitted[f"v1_{view}"] == emitted[f"v2_{view}"]
    assert aligned_groups["schema_only"] == []
    assert aligned_groups["physical_zero_group"] == [*aligned_groups["v2"][:1], 0, *aligned_groups["v2"][1:]]
    print(f"Checked {len(emitted)} strict streams from {sum(map(len, aligned_groups.values()))} original groups, "
          f"{binary_nodes} Binary nodes, exact EOS, eleven source refusals and three target refusals")
    return {"source_pins": "../parquet-recursive-physical-events-oracle/fixtures.json",
            "groups": aligned_groups, "output_ipc": EVENTS["NATIVE"]["fingerprints"](emitted)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    args = parser.parse_args()
    path = HERE / "fixtures.json"
    with tempfile.TemporaryDirectory() as scratch:
        actual = verify(Path(scratch))
    if args.regenerate:
        path.write_text(json.dumps(actual, indent=2) + "\n", encoding="utf-8")
    else:
        assert actual == json.loads(path.read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
