"""Compare original mixed IPC observations with checked Parquet output and wire bytes."""

from importlib.metadata import version
import json
from pathlib import Path
import platform
import runpy
import struct
import tempfile

import pyarrow as pa


HERE = Path(__file__).resolve().parent
NATIVE = runpy.run_path(str(HERE.parent / "parquet-recursive-mixed-writer-oracle/check.py"))
IPC = runpy.run_path(str(HERE.parent / "arrow-recursive-boolean-stream-oracle/check.py"))
BATCH = IPC["BATCH"]
metadata, read_record, EOS = (IPC[key] for key in ("metadata", "read_record", "EOS"))
SCHEMA = BATCH["SCHEMA"]
lst = NATIVE["lst"]
fingerprints = NATIVE["NATIVE"]["fingerprints"]
MIXED, V2, EVENTS, ROWS, LAYOUT = (NATIVE[key] for key in ("MIXED", "V2", "EVENTS", "ROWS", "LAYOUT"))


LEAN = """
module

import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.Defs

open Silmaril Silmaril.Formats
open Silmaril.Relational
open Parquet.RecursiveSchema.Tree.Mixed
open Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc
open Parquet.RecursiveSchema.ListPath.Rows (Atom)
open Arrow.RecursiveSchema (LogicalKind Schema)
open Arrow.RecursiveSchema.Batch.Rows (Observation)
open Arrow.RecursiveSchema.Stream (Trace)
open Arrow.RecursiveSchema.Stream.Events (Signature)

set_option maxRecDepth 8192

private def load (folder : System.FilePath) (label : String) : IO KBytes := do
  let bytes ← IO.FS.readBinFile (folder / (label ++ ".arrows"))
  return KBytes.ofChunks 1 bytes.size (bytes.data.toList.map UInt8.toNat)

private def take {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError (reprStr cause))

private inductive View where
  | full | reverse | items | duplicate | empty

private def View.columns (view : View) (source : Signature LogicalKind) : Scan.Projection source :=
  let positions := List.finRange source.width
  match view with
  | .full => .id source
  | .reverse => .ofArray positions.reverse.toArray
  | .items => .ofArray (positions.drop 2).toArray
  | .duplicate => .ofArray (positions.take 1 ++ positions.take 1).toArray
  | .empty => .ofArray #[]

private def exhausted (ipc : Arrow.RecursiveSchema.Batch.Limits) : Limits :=
  { ipc := ipc, parquet.maxGroups := 0, parquet.schema.maxFileBytes := 0, parquet.chunk.maxBodyBytes := 0 }

private def openFailure (folder : System.FilePath) (label : String)
    (wanted : Arrow.RecursiveSchema.Error) : IO Unit := do
  let source ← load folder label
  for limits in [({} : Limits), exhausted {}] do
    let .error (.openError actual) := convert limits source true View.empty.columns |
      throw (IO.userError s!"expected an original opening refusal for {label}")
    unless actual = wanted do throw (IO.userError s!"wrong opening cause for {label}: {repr actual}")

private def terminalFailure (folder : System.FilePath) (label : String) (view : View)
    (ipc : Arrow.RecursiveSchema.Batch.Limits) (wanted : Trace LogicalKind)
    (expectedPrefix : List Observation) : IO Unit := do
  let source ← load folder label
  for limits in [({ ipc := ipc } : Limits), exhausted ipc] do
    let .error (.terminal actual completed) := convert limits source true view.columns |
      throw (IO.userError s!"expected an original terminal refusal for {label}")
    unless actual == wanted && completed == expectedPrefix do
      throw (IO.userError s!"wrong original cursor, cause or projected prefix for {label}: {repr actual}")

private def writerFailure (folder : System.FilePath) (label : String) (view : View) (limits : Limits)
    (wanted : Writer.Error) : IO Unit := do
  let .error (.writer actual) := convert limits (← load folder label) true view.columns |
    throw (IO.userError s!"expected a typed target refusal for {label}")
  unless actual = wanted do throw (IO.userError s!"wrong target cause for {label}: {repr actual}")

private def check (folder : System.FilePath) (label outputName : String) (view : View)
    (wanted : Trace LogicalKind) (declaration : Schema LogicalKind) (batches : List Observation)
    (atoms : List (List (List (Atom Rows.Payload)))) : IO Unit := do
  let source ← load folder label
  let limits : Limits := { ipc.schema.ipc.batches := wanted.batches.length }
  let original ← take (Arrow.RecursiveSchema.Stream.readFor LogicalKind limits.ipc source)
  unless original == wanted do throw (IO.userError s!"original IPC trace differs for {label}")
  let output ← take (convert limits source true view.columns)
  let reopened ← take (openFile {} output.bytes)
  unless Rows.Events.fields reopened.schema == declaration.fields do
    throw (IO.userError s!"emitted positional declaration differs for {outputName}")
  unless reopened.snapshot.groupCount == batches.length && batches.length == atoms.length do
    throw (IO.userError s!"emitted group count differs for {outputName}")
  for ((batch, slots), ordinal) in (batches.zip atoms).zipIdx do
    let group ← take (Rows.readGroupChecked reopened.schema {} ordinal)
    unless group.observation == batch && decide ((Writer.originalTraces group).toList = slots) do
      throw (IO.userError s!"native observation or physical slots differ for {outputName}, group {ordinal}")
  IO.FS.writeBinFile (folder / (outputName ++ ".parquet")) output.bytes.data

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def write_stream(schema, batches, *, legacy=False):
    sink = pa.BufferOutputStream()
    options = pa.ipc.IpcWriteOptions(metadata_version=pa.ipc.MetadataVersion.V5, use_legacy_format=legacy)
    with pa.ipc.new_stream(sink, schema, options=options) as writer:
        for batch in batches:
            writer.write_batch(batch)
    return sink.getvalue().to_pybytes()


def hidden_batch(schema, rows):
    arrays = [pa.array([row[field.name] for row in rows], type=field.type) for field in schema]
    lists = arrays[2]
    items = lists.values
    fields = list(items.type)
    children = [items.field(i).to_pylist() for i in range(len(fields))]
    hidden = [i for i, valid in enumerate(items.is_valid().to_pylist()) if not valid]
    for i in hidden:
        for column, value in zip(children, (True, -117, [True, False, True], [-2**63]), strict=True):
            column[i] = value
    nested = pa.StructArray.from_arrays([pa.array(values, type=field.type)
                                       for values, field in zip(children, fields, strict=True)],
                                      fields=fields, mask=items.is_null())
    arrays[2] = pa.ListArray.from_arrays(lists.offsets, nested, type=lists.type, mask=lists.is_null())
    return pa.RecordBatch.from_arrays(arrays, schema=schema), hidden


def fixtures():
    schema, (first, last) = MIXED["schema_and_rows"]()
    schema = schema.set(0, pa.field("flag", pa.bool_()))
    groups = [[dict(row, flag=None if i % 5 == 0 else row["flag"]) for i, row in enumerate(rows)]
              for rows in (first, [], last)]
    batches, hidden = zip(*(hidden_batch(schema, rows) for rows in groups), strict=True)
    genuine = {
        "mixed": write_stream(schema, batches),
        "schema_only": write_stream(schema, []),
        "legacy": write_stream(schema, [], legacy=True),
        "duplicate_decl": write_stream(pa.schema([pa.field("flag", pa.bool_()), pa.field("flag", pa.int64())]), []),
        "named_boolean": write_stream(pa.schema([pa.field("flag", pa.bool_())]), []),
    }
    original = IPC["observe"](genuine["mixed"])
    assert len(original[3]) == 3 and [record.rows for record, _, _ in original[3]] == [17, 0, 17]
    for rows, (_, batch, _), invisible in zip(groups, original[3], hidden, strict=True):
        assert batch.to_pylist() == rows
        if rows:
            assert invisible
            items = batch.column(2).values
            for i in invisible:
                assert not items[i].is_valid
                assert items.field("key")[i].as_py() is True
                assert items.field("flags")[i].as_py() == [True, False, True]
                assert items.field("scores")[i].as_py() == [-2**63]
    following = original[3][-1][0]
    assert following.nodes[0] == (17, 4) and following.buffers[1][1] == 3
    wrong_nulls = BATCH["BATCH"]["edit_record"](genuine["mixed"], following, following.node_start + 8, "q", 0)
    assert wrong_nulls[:following.start] == genuine["mixed"][:following.start]
    authored = {"late_null_count": wrong_nulls, "trailing": genuine["mixed"] + EOS,
                "truncated_eos": genuine["mixed"][:-1], "eos_without_schema": EOS}

    raw, _ = metadata(genuine["named_boolean"])
    root, count = SCHEMA["root_vector"](raw)
    assert count == 1
    field = SCHEMA["target"](raw, root)
    assert SCHEMA["slot"](raw, field, 0) is not None
    vtable = field - struct.unpack_from("<i", raw, field)[0]
    absent = bytearray(genuine["named_boolean"])
    struct.pack_into("<H", absent, 8 + vtable + 4, 0)
    changed, _ = metadata(absent)
    assert SCHEMA["slot"](changed, field, 0) is None
    authored["absent_name"] = bytes(absent)
    return schema, groups, genuine, authored, original


def observations(schema, groups):
    return lst(ROWS["observation_term"](rows, schema) for rows in groups)


def raw_trace(original, count, ending):
    return f"⟨⟨{lst(field for field, _ in original[1])}⟩, {original[2]}, " \
           f"{lst(term for _, _, term in original[3][:count])}, {ending}⟩"


def typed_atoms(schema, groups):
    nullable = schema.get_field_index("flag") >= 0 and schema.field("flag").nullable

    def payload(kind, value):
        if value is None:
            return "none"
        if kind == "boolean":
            return f"some (.boolean {str(value).lower()})"
        return f"some (.signed (.{kind} ({value})))"

    return lst(lst(lst(f"⟨{rep}, {definition}, {payload(LAYOUT[column][5], value)}⟩"
                       for rep, definition, value in NATIVE["trace"](rows, column, nullable))
                   for column in NATIVE["projected_columns"](schema))
               for rows in groups)


def verify(folder):
    producer = json.loads((ROWS["LEAF_DIR"] / "fixtures.json").read_text(encoding="utf-8"))["producer"]
    assert platform.python_implementation() == "CPython" and platform.python_version() == producer["cpython"]
    assert pa.__version__ == producer["pyarrow"] and version("thrift") == producer["thrift"]
    schema, groups, genuine, authored, original = fixtures()
    opened = {"mixed": original, "schema_only": IPC["observe"](genuine["schema_only"])}
    views = {"full": schema, "reverse": pa.schema(list(schema)[::-1]), "items": pa.schema([schema[2]]),
             "duplicate": pa.schema([schema[0], schema[0]]), "empty": pa.schema([])}
    output_profiles = {"mixed_full": ("mixed", "full", groups), "mixed_reverse": ("mixed", "reverse", groups),
                       "mixed_items": ("mixed", "items", groups), "schema_only": ("schema_only", "reverse", [])}
    lines = [LEAN]
    for label, (source, view, rows) in output_profiles.items():
        trace = opened[source]
        wanted = raw_trace(trace, len(rows), f".eos {len(rows)} {trace[4]}")
        selected = views[view]
        lines.append(f'  check folder "{source}" "{label}" .{view} {wanted} '
                     f'{NATIVE["declaration"](selected)} {observations(selected, rows)} {typed_atoms(selected, rows)}')

    late = original[3][-1][0].start
    eos = original[4]
    failures = (
        ("late_null_count", 2, late, ".rows (.source (.nullCount 0 0 4))", "{}"),
        ("mixed", 2, late, ".batchLimit", "{ schema.ipc.batches := 2 }"),
        ("trailing", 3, eos, ".trailingBytes", "{}"),
        ("truncated_eos", 3, eos, ".envelope (.malformed .truncated)", "{}"),
    )
    for label, count, offset, cause, limits in failures:
        trace = raw_trace(original, count, f".failed {count} {offset} ({cause})")
        for view, selected in views.items():
            lines.append(f'  terminalFailure folder "{label}" .{view} {limits} {trace} '
                         f'{observations(selected, groups[:count])}')

    lines.extend([
        '  openFailure folder "legacy" (.envelope (.unsupported .legacyFraming))',
        '  openFailure folder "eos_without_schema" .expectedSchema',
        '  writerFailure folder "mixed" .empty {} (.schema .emptyRoot)',
        '  writerFailure folder "mixed" .duplicate {} (.schema (.duplicate ["flag"]))',
        '  writerFailure folder "duplicate_decl" .full {} (.schema (.duplicate ["flag"]))',
        '  writerFailure folder "absent_name" .full {} (.schema (.missingName []))',
        '  writerFailure folder "mixed" .reverse (exhausted {}) (.groupLimit 3)',
        '  writerFailure folder "mixed" .items { parquet.chunk.maxBodyBytes := 0 } (.page 0 0 (.bodyLimit 0))',
        '  writerFailure folder "schema_only" .reverse { parquet.schema.maxFileBytes := 11 } (.schema .fileLimit)',
    ])
    for label, wire in (genuine | authored).items():
        (folder / f"{label}.arrows").write_bytes(wire)
    V2["run_lean"](folder, "MixedTreeFromIpc.lean", lines)

    emitted, pages, crossings = {}, 0, 0
    for label, (_, view, source_rows) in output_profiles.items():
        wire = (folder / f"{label}.parquet").read_bytes()
        selected = views[view]
        rows = [[{field.name: row[field.name] for field in selected} for row in group] for group in source_rows]
        count, packed = NATIVE["inspect"](wire, selected, rows, True, crossing_min=2, require_empty_nullable=False)
        pages += count
        crossings += packed
        emitted[label] = wire
    print(f"Checked {len(emitted)} strict IPC conversions, {pages} V1 pages, {crossings} multibyte Boolean suffixes, "
          "six source and seven target controls")
    return {"producer": producer, "genuine_ipc": fingerprints(genuine), "authored_ipc": fingerprints(authored),
            "emitted_parquet": fingerprints(emitted)}


def main():
    pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as scratch:
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
