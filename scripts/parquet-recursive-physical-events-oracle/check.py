"""Check abstract Arrow Events from native mixed Parquet against pinned PyArrow."""

import json
from pathlib import Path
import runpy
import tempfile

import pyarrow as pa
import pyarrow.parquet as pq


HERE = Path(__file__).resolve().parent
ROWS = runpy.run_path(str(HERE.parent / "parquet-recursive-physical-rows-oracle/check.py"))
PROFILE, BINARY, EVENTS, NATIVE, V2, lst = (
    ROWS[key] for key in ("PROFILE", "BINARY", "EVENTS", "NATIVE", "V2", "lst")
)
VIEWS = {"full": (0, 1), "reverse": (1, 0), "repeat": (1, 0, 1), "tag": (1,), "empty": ()}


LEAN = """
module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Defs

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open RecursiveSchema.Tree.Physical.Rows (Payload Value Observation)
open RecursiveSchema.Tree.Physical.Rows.Events
open Arrow.RecursiveSchema.Stream.Events (declarations)

set_option maxRecDepth 8192

local instance : BEq Payload := ⟨fun left right => decide (left = right)⟩
deriving instance BEq for Value

private def load (folder : System.FilePath) (label : String) : IO Bytes :=
  return ⟨← IO.FS.readBinFile (folder / (label ++ ".parquet"))⟩

private def select (name : String) (source : Signature) : Scan.Projection source :=
  let indices := List.finRange source.width
  match name with
  | "reverse" => .ofArray indices.reverse.toArray
  | "repeat" => .ofArray (indices.drop 1 ++ indices).toArray
  | "tag" => .ofArray (indices.drop 1).toArray
  | "empty" => .ofArray #[]
  | _ => .id source

private def check (input : Bytes) (view : String)
    (wantedFields : List (Option String × Arrow.RecursiveSchema.Field LogicalKind))
    (wanted : List Observation) (ending : Arrow.Events.Termination Error) : IO Unit := do
  let .ok ⟨source, trace⟩ := readProjected {} {} input (select view) |
    throw (IO.userError "expected an opened Physical Tree trace")
  unless declarations source == wantedFields do
    throw (IO.userError s!"wrong ordered declaration for {view}: {repr (declarations source)}")
  let actual := trace.batches.map eraseBatch
  unless actual.map (·.rowCount) == wanted.map (·.rowCount) &&
      actual.map (·.rows) == wanted.map (·.rows) do
    throw (IO.userError s!"wrong batches, counts or typed rows for {view}")
  unless trace.termination = ending do
    throw (IO.userError s!"wrong original terminal outcome for {view}")

private def badOpen (input : Bytes) (view : String) (wanted : Error) : IO Unit := do
  let .error cause := readProjected {} {} input (select view) |
    throw (IO.userError "expected original open refusal")
  unless cause = wanted do throw (IO.userError (reprStr cause))

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def field_term(field):
    field_type = field.type
    if pa.types.is_struct(field_type):
        kind, children = "(.wire .struct)", list(field_type)
    elif pa.types.is_list(field_type):
        kind, children = "(.wire .list)", [field_type.value_field]
    else:
        if pa.types.is_binary(field_type):
            kind = ".binary"
        elif pa.types.is_boolean(field_type):
            kind = ".boolean"
        elif pa.types.is_int32(field_type):
            kind = "(.wire .int32)"
        else:
            assert pa.types.is_int64(field_type)
            kind = "(.wire .int64)"
        children = []
    return f".node (some {json.dumps(field.name)}) {str(field.nullable).lower()} {kind} {lst(map(field_term, children))}"


def batch_term(rows, fields):
    return f"⟨{len(rows)}, {lst(lst(ROWS['cell'](row[field.name], field.type) for field in fields) for row in rows)}⟩"


def append_views(code, label, schema, groups, ending):
    for name, indices in VIEWS.items():
        fields = [schema[index] for index in indices]
        selected = lst(f"(some {json.dumps(field.name)}, {field_term(field)})" for field in fields)
        batches = lst(batch_term(group, fields) for group in groups)
        code.append(f'  check (← load folder "{label}") "{name}" {selected} {batches} ({ending})')


def observe(schema, wire, expected):
    file = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
    assert file.schema_arrow.equals(schema, check_metadata=True)
    groups = [file.read_row_group(group).to_pylist() for group in range(file.num_row_groups)]
    assert groups == expected
    return groups


def verify(folder):
    schema, groups = PROFILE["inputs"]()
    schema = schema.append(pa.field("tag", pa.bool_(), nullable=False))
    for group in groups:
        for index, row in enumerate(group):
            row["tag"] = bool(index % 3)
    write = BINARY["write"]
    genuine = {f"v{version}": write(schema, groups, version, column_encoding="PLAIN") for version in (1, 2)}
    genuine["schema_only"] = write(schema, [], 2, column_encoding="PLAIN")

    original = {v: BINARY["inspect"](genuine[f"v{v}"], schema, groups, v) for v in (1, 2)}
    topology, topology_error = ROWS["topology_control"](genuine["v1"], groups[1], original[1])
    crc, crc_error = PROFILE["crc_control"](genuine["v2"], original[2], 2, 2)
    footer = PROFILE["footer_controls"](genuine["v1"])
    zero = EVENTS["physical_zero_group"](genuine["v2"])
    authored = {"late_topology": topology, "late_crc": crc, "physical_zero_group": zero,
                "duplicate_path": footer["duplicate_path"]}

    code = [LEAN]
    for label, expected in (("v1", groups), ("v2", groups), ("schema_only", [])):
        append_views(code, label, schema, observe(schema, genuine[label], expected), ".eos")
    append_views(code, "physical_zero_group", schema, observe(schema, zero, [groups[0], [], groups[1]]), ".eos")

    for label, error in (("late_topology", topology_error), ("late_crc", f"(.leaf 1 {crc_error})")):
        file = pq.ParquetFile(pa.BufferReader(authored[label]), page_checksum_verification=True)
        prefix = [file.read_row_group(0).to_pylist()]
        assert prefix == groups[:1]
        append_views(code, label, schema, prefix, f".readError (.group 1 {error})")
    for view in ("full", "tag", "empty"):
        code.append(f'  badOpen (← load folder "duplicate_path") "{view}" '
                    '(.openError (.original (.snapshot (.invalidMetadata .schema))))')

    for label, wire in (genuine | authored).items():
        (folder / f"{label}.parquet").write_bytes(wire)
    V2["run_lean"](folder, "RecursivePhysicalEvents.lean", code)
    print("Checked five positional views on each of four accepted carriers and two late failures, "
          "including views omitting the failing field, plus three typed open-error views")
    return {"producer": BINARY["TREE"]["COMPILER"]["BASE"]["producer"](),
            "genuine_parquet": NATIVE["fingerprints"](genuine),
            "authored_parquet": NATIVE["fingerprints"](authored)}


def main():
    with tempfile.TemporaryDirectory() as scratch:
        pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
