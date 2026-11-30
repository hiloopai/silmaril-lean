"""Check strict recursive Binary IPC and positional Events against original wire and PyArrow."""

import json
from pathlib import Path
import platform
import runpy
import subprocess
import tempfile

import pyarrow as pa


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BATCH = runpy.run_path(str(HERE.parent / "arrow-recursive-binary-batch-oracle/check.py"))
SCHEMA = BATCH["SCHEMA"]
metadata, read_record, lean_list, field_term, EOS = (
    BATCH[key] for key in ("metadata", "read_record", "lean_list", "field_term", "EOS")
)


LEAN = """
module

public meta import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.Defs
public meta import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Defs

open Silmaril Silmaril.Relational
open Silmaril.Formats.Arrow.RecursiveSchema (Field LogicalKind)
open Silmaril.Formats.Arrow.RecursiveSchema.Binary (Kind)
open Silmaril.Formats.Arrow.RecursiveSchema.Binary
open Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream
open Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events (declarations)

set_option maxRecDepth 8192

private meta def load (folder : System.FilePath) (name : String) : IO KBytes := do
  let bytes ← IO.FS.readBinFile (folder / (name ++ ".arrows"))
  return KBytes.ofChunks 1 bytes.size (bytes.data.toList.map UInt8.toNat)

private meta def checkTrace (input : KBytes) (limits : Limits) (wanted : Trace) : IO Unit := do
  let .ok trace := readTrace limits input | throw (IO.userError "source failed to open")
  unless trace == wanted do throw (IO.userError "original frame chain or observations differ")
  match read limits input, wanted.terminal with
  | .ok checked, .eos .. =>
    unless checked == trace do throw (IO.userError "strict success differs from trace")
  | .error actual, .failed ordinal offset cause =>
    unless actual = .failed ordinal offset cause do throw (IO.userError (reprStr actual))
  | _, _ => throw (IO.userError "strict read disagrees with EOS")

private meta def select (view : String) (source : Events.Signature) : Scan.Projection source :=
  let indices := (List.finRange source.width).reverse
  match view with
  | "reverse" => .ofArray indices.toArray
  | "repeat" => .ofArray (indices ++ indices.take 1).toArray
  | "flag" => .ofArray (indices.take 1).toArray
  | "empty" => .ofArray #[]
  | _ => .id source

private meta def checkEvents (input : KBytes) (limits : Limits) (view : String)
    (fields : List (Option String × Field Kind)) (batches : List Rows.Observation)
    (ending : Silmaril.Formats.Arrow.Events.Termination Error) : IO Unit := do
  let .ok ⟨signature, events⟩ := Events.readProjected limits input (select view) |
    throw (IO.userError "Events source failed to open")
  unless declarations signature == fields &&
      events.batches.map Events.eraseBatch == batches &&
      events.batches.map (·.rowCount) == batches.map (·.rowCount) &&
      events.termination = ending do
    throw (IO.userError s!"wrong projected declaration, prefix or end in {view}")

private meta def openRefusal (input : KBytes) : IO Unit := do
  let .error native := read {} input | throw (IO.userError "strict open accepted EOS as schema")
  let .error events := Events.readProjected {} input (select "empty") |
    throw (IO.userError "Events open accepted EOS as schema")
  unless native = .schema .expectedSchema ∧ events = native do
    throw (IO.userError "the source opening cause changed")

private meta def previous (input : KBytes) (position : Nat) : IO Unit := do
  let .error signed := Silmaril.Formats.Arrow.RecursiveSchema.Stream.readTrace {} input |
    throw (IO.userError "signed profile admitted Binary")
  let .error mixed := Silmaril.Formats.Arrow.RecursiveSchema.Stream.readTraceFor LogicalKind {} input |
    throw (IO.userError "Boolean/signed profile admitted Binary")
  let cause : Silmaril.Formats.Arrow.RecursiveSchema.Error := .field position (.unsupported (.fieldType 4))
  unless signed = cause ∧ mixed = cause do throw (IO.userError "predecessor refusals differ")

public meta def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def produce():
    predecessor = BATCH["produce"]()
    with pa.ipc.open_stream(predecessor["nested"]) as reader:
        schema = reader.schema
        populated, zero = list(reader)
    different_rows = populated.slice(1, 4)
    different = pa.record_batch(
        [pa.array(column.to_pylist(), type=field.type)
         for column, field in zip(different_rows, schema, strict=True)], schema=schema,
    )
    sink = pa.BufferOutputStream()
    with pa.ipc.new_stream(sink, schema) as writer:
        for batch in (populated, zero, different):
            writer.write_batch(batch)
    return {"nested": sink.getvalue().to_pybytes(), "schema_only": predecessor["schema_only"]}


def cell_term(kind, value):
    if value is None:
        return "none"
    if pa.types.is_binary(kind):
        return f"some (.binary {list(value)})"
    if pa.types.is_boolean(kind):
        return f"some (.boolean {str(value).lower()})"
    if pa.types.is_struct(kind):
        fields = lean_list(cell_term(field.type, value[field.name]) for field in kind)
        return f"some (.struct {fields})"
    if pa.types.is_list(kind):
        return f"some (.list {lean_list(cell_term(kind.value_type, element) for element in value)})"
    assert kind in (pa.int32(), pa.int64())
    return f"some (.int{kind.bit_width} ({value}))"


def observation(batch, indices):
    columns = [batch.column(index).to_pylist() for index in indices]
    rows = (lean_list(cell_term(batch.schema[index].type, column[row])
                      for index, column in zip(indices, columns, strict=True)) for row in range(batch.num_rows))
    return f"⟨{batch.num_rows}, {lean_list(rows)}⟩"


def observe(contents):
    schema_bytes, schema_end = metadata(contents)
    cursor = schema_end
    records = []
    with pa.ipc.open_stream(contents) as reader:
        fields = list(reader.schema)
        original = list(SCHEMA["original_fields"](schema_bytes, *SCHEMA["root_vector"](schema_bytes),
                                                  (4, 6, 12, 13)))
        assert [item[0] for item in original] == list(map(SCHEMA["pyarrow_field"], fields))
        binary_position = next(position for _, position, tag, _ in
                               SCHEMA["all_nodes"](schema_bytes, original) if tag == 4)
        for batch in reader:
            record = read_record(contents, cursor)
            _, windows = BATCH["inspect"](record, batch)
            records.append((record, batch, windows))
            cursor = record.end
    assert contents[cursor:] == EOS
    return fields, schema_end, records, cursor, binary_position


def append_checks(code, label, original, count, terminal=None, limits="{}"):
    fields, schema_end, records, eos, _ = original
    full = list(range(len(fields)))
    field_terms = [field_term(SCHEMA["pyarrow_field"](field)) for field in fields]
    prefix = records[:count]
    if terminal is None:
        native_end, event_end = f".eos {count} {eos}", ".eos"
    else:
        offset, cause = terminal
        native_end = f".failed {count} {offset} ({cause})"
        event_end = f".readError ({native_end})"
    batches = lean_list(
        f"⟨{ordinal}, {record.start}, {len(record.metadata)}, {len(record.body)}, {observation(batch, full)}⟩"
        for ordinal, (record, batch, _) in enumerate(prefix)
    )
    line = f'  checkTrace (← load folder "{label}") {limits}'
    code.append(f"{line} ⟨⟨{lean_list(field_terms)}⟩, {schema_end}, {batches}, {native_end}⟩")
    views = {"full": full, "reverse": full[::-1], "repeat": full[::-1] + full[-1:],
             "flag": full[-1:], "empty": []}
    for view, indices in views.items():
        selected = lean_list(f"(some {json.dumps(fields[i].name)}, {field_terms[i]})" for i in indices)
        batches = lean_list(observation(batch, indices) for _, batch, _ in prefix)
        code.append(f'  checkEvents (← load folder "{label}") {limits} "{view}" {selected} {batches} ({event_end})')


def verify(folder):
    genuine = produce()
    source = genuine["nested"]
    nested = observe(source)
    schema_only = observe(genuine["schema_only"])
    records = nested[2]
    assert [batch.num_rows for _, batch, _ in records] == [6, 0, 4] and not schema_only[2]
    last, _, windows = records[-1]
    node, _, offsets, _, _, _, _, _ = windows[0]
    changed = BATCH["BATCH"]["edit_body"](source, last, offsets[0], "i", -1) + b"\x00"
    assert changed[:last.start] == source[:last.start]
    authored = {
        "late_binary_first": changed,
        "late_truncated_body": source[:last.end - 1],
        "missing_eos": source[:-8],
        "short_eos": source[:-4],
        "trailing_byte": source + b"\x00",
        "eos_without_schema": EOS,
    }
    at_end = nested[3]
    code = [LEAN]
    append_checks(code, "nested", nested, 3)
    append_checks(code, "schema_only", schema_only, 0, limits="{ schema.ipc.batches := 0 }")
    append_checks(code, "nested", nested, 3, limits="{ schema.ipc.batches := 3 }")
    append_checks(code, "late_binary_first", nested, 2, (
        last.start, f".rows (.source (.binary {node} (.offsetNegative 0 4294967295)))"))
    append_checks(code, "late_truncated_body", nested, 2, (last.start, ".batch (.body (.malformed .truncated))"))
    append_checks(code, "late_binary_first", nested, 2, (last.start, ".batchLimit"),
                  limits="{ schema.ipc.batches := 2 }")
    for name in ("missing_eos", "short_eos"):
        append_checks(code, name, nested, 3, (at_end, ".envelope (.malformed .truncated)"))
    append_checks(code, "trailing_byte", nested, 3, (at_end, ".trailingBytes"))
    code.extend([
        '  openRefusal (← load folder "eos_without_schema")',
        f'  previous (← load folder "nested") {nested[4]}',
    ])
    for name, contents in (genuine | authored).items():
        (folder / f"{name}.arrows").write_bytes(contents)
    driver = folder / "BinaryStream.lean"
    driver.write_text("\n".join(code), encoding="utf-8")
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                    "--run", str(driver), str(folder)], cwd=ROOT, check=True)
    print("Checked three original batches, exact frame offsets, five Events views, "
          "schema-only EOS, seven typed refusals and both predecessor admissions")
    fingerprint = SCHEMA["fingerprint"]
    return {
        "producer": {"cpython": platform.python_version(), "pyarrow": pa.__version__},
        "genuine_ipc": {name: fingerprint(data) for name, data in genuine.items()},
        "authored_ipc": {name: fingerprint(data) for name, data in authored.items()},
    }


def main():
    pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as scratch:
        assert platform.python_implementation() == "CPython"
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
