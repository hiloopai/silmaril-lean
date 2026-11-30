"""Check strict recursive Binary IPC to canonical Parquet with PyArrow and independent wire readers."""

import argparse
from importlib.metadata import version
import json
from pathlib import Path
import platform
import runpy
import subprocess
import tempfile

import pyarrow as pa


HERE = Path(__file__).resolve().parent
WRITER = runpy.run_path(str(HERE.parent / "parquet-recursive-physical-writer-oracle/check.py"))
IPC = WRITER["IPC"]
IPC_PINS = HERE.parent / "arrow-recursive-binary-stream-oracle/fixtures.json"
PRODUCER = {"cpython": "3.13.5", "pyarrow": "26.0.1", "thrift": "0.25.0"}
HIDDEN = {b"hidden struct", b"hidden packet", b"hidden required", b"hidden in null list", b"hidden list"}
VIEWS = {
    "identity": [0, 1, 2], "reverse": [2, 1, 0], "subset": [2], "tail": [1], "repeat": [2, 1, 0, 2], "empty": [],
}


LEAN = """
module

import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Writer.FromIpc.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Writer.FromIpc.Defs

open Silmaril Silmaril.Formats Silmaril.Relational
open Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc
open Arrow.RecursiveSchema.Stream.Events (declarations fieldName)
open Arrow.RecursiveSchema hiding Limits

set_option maxRecDepth 8192

private def take {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError (reprStr cause))

private def load (folder : System.FilePath) (name : String) : IO KBytes := do
  let bytes ← IO.FS.readBinFile (folder / (name ++ ".arrows"))
  return KBytes.ofChunks 1 bytes.size (bytes.data.toList.map UInt8.toNat)

private def select (view : String) (source : Signature) : Scan.Projection source :=
  let reversed := (List.finRange source.width).reverse
  match view with
  | "reverse" => .ofArray reversed.toArray
  | "subset" => .ofArray (reversed.take 1).toArray
  | "tail" => .ofArray ((reversed.drop 1).take 1).toArray
  | "repeat" => .ofArray (reversed ++ reversed.take 1).toArray
  | "empty" => .ofArray #[]
  | _ => .id source

private def emit (folder : System.FilePath) (source label view : String) (checksum : Bool)
    (limits : Limits) (fields : List (Field Binary.Kind)) (batches : List Binary.Rows.Observation) : IO Unit := do
  let input ← load folder source
  let output ← take (convert limits input checksum (select view))
  let ⟨schema, trace⟩ ← take (Parquet.RecursiveSchema.Tree.Physical.Rows.Events.read
    limits.parquet.tree.schema.snapshot limits.parquet.reader output.bytes)
  unless declarations schema == fields.map (fun field => (fieldName field, field)) do
    throw (IO.userError s!"wrong reopened declaration for {label}")
  let observed := trace.batches.map
    (Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.ipcObservation ∘
      Parquet.RecursiveSchema.Tree.Physical.Rows.Events.eraseBatch)
  unless observed == batches && decide (trace.termination = .eos) do
    throw (IO.userError s!"wrong reopened observations or termination for {label}")
  IO.FS.writeBinFile (folder / (label ++ ".parquet")) output.bytes.data

private def writerRefusal (input : KBytes) (view : String) (limits : Limits)
    (wanted : Parquet.RecursiveSchema.Tree.Physical.Writer.Error) : IO Unit := do
  let .error (.writer actual) := convert limits input false (select view) |
    throw (IO.userError s!"expected typed writer refusal {repr wanted}")
  unless actual = wanted do throw (IO.userError s!"expected {repr wanted}, got {repr actual}")

private def terminalRefusal (input : KBytes) (view : String) (limits : Limits)
    (wanted : Binary.Stream.Error) (expectedPrefix : List Binary.Rows.Observation) : IO Unit := do
  let .error (.terminal cause actual) := convert limits input false (select view) |
    throw (IO.userError s!"expected source terminal refusal {repr wanted} for {view}")
  unless cause = wanted do throw (IO.userError s!"wrong terminal cause for {view}: {repr cause}")
  unless actual == expectedPrefix do throw (IO.userError s!"wrong terminal prefix for {view}")

private def openRefusal (input : KBytes) : IO Unit := do
  let .error (.openError cause) := convert { parquet.tree.maxGroups := 0 } input false (select "empty") |
    throw (IO.userError "expected source open refusal")
  unless cause = .schema .expectedSchema do throw (IO.userError (reprStr cause))

private def predecessors (input : KBytes) (position : Nat) : IO Unit := do
  let .error (.openError signed) := Parquet.RecursiveSchema.Tree.Writer.FromIpc.convert {} input |
    throw (IO.userError "signed reverse bridge accepted Binary")
  let .error (.openError mixed) := Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.convert {} input |
    throw (IO.userError "mixed reverse bridge accepted Binary")
  let cause : Arrow.RecursiveSchema.Error := .field position (.unsupported (.fieldType 4))
  unless signed = cause ∧ mixed = cause do throw (IO.userError "predecessor Binary refusals differ")

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def ipc_stream(schema, batches, *, compression=None):
    sink = pa.BufferOutputStream()
    options = pa.ipc.IpcWriteOptions(metadata_version=pa.ipc.MetadataVersion.V5, compression=compression)
    with pa.ipc.new_stream(sink, schema, options=options) as writer:
        for batch in batches:
            writer.write_batch(batch)
    return sink.getvalue().to_pybytes()


def check_scaling(folder):
    schema = pa.schema([pa.field("value", pa.binary())])

    def batch(values):
        return pa.record_batch([pa.array(values, pa.binary())], schema=schema)

    for rows in (1024, 2048, 4096, 8192):
        values = (None, b"", b"\x00\xff") * ((rows + 2) // 3)
        large = ipc_stream(schema, [batch(values[:rows])])
        (folder / f"rows-{rows}.arrows").write_bytes(large)
    (folder / "large-missing-eos.arrows").write_bytes((folder / "rows-8192.arrows").read_bytes()[:-8])
    groups = ipc_stream(schema, [batch([b"first"])] + [batch([])] * 510 + [batch([b"last"])])
    (folder / "many-groups.arrows").write_bytes(groups)

    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run",
                    str(HERE / "Scaling.lean"), str(folder)], cwd=HERE.parent.parent, check=True)


def leaf_paths(field):
    kind = field.type
    if pa.types.is_list(kind):
        children = [kind.value_field]
    elif pa.types.is_struct(kind):
        children = list(kind)
    else:
        yield (field,)
        return
    for child in children:
        for path in leaf_paths(child):
            yield (field, *path)


def slots(path, value, rep=0, definition=0, depth=0):
    field, *rest = path
    if value is None:
        assert field.nullable
        yield rep, definition, None
        return
    definition += int(field.nullable)
    if pa.types.is_list(field.type):
        if not value:
            yield rep, definition, None
        for index, element in enumerate(value):
            yield from slots(rest, element, rep if index == 0 else depth + 1, definition + 1, depth + 1)
    elif pa.types.is_struct(field.type):
        yield from slots(rest, value[rest[0].name], rep, definition, depth)
    else:
        yield rep, definition, value


def expected_slots(schema):
    paths = [path for field in schema for path in leaf_paths(field)]

    def column_slots(rows, column):
        path = paths[column]
        return [slot for row in rows for slot in slots(path, row[path[0].name])]

    return column_slots


def verify(folder):
    fingerprint = IPC["SCHEMA"]["fingerprint"]
    original = IPC["produce"]()["nested"]
    original_pin = json.loads(IPC_PINS.read_text(encoding="utf-8"))["genuine_ipc"]["nested"]
    assert fingerprint(original) == original_pin
    with pa.ipc.open_stream(original) as reader:
        schema = pa.schema([WRITER["canonical_list_field"](field) for field in reader.schema])
        batches = [pa.record_batch(list(batch.columns), schema=schema) for batch in reader]
    canonical = ipc_stream(schema, batches)
    fields, schema_end, records, eos, binary_decl = IPC["observe"](canonical)
    assert fields == list(schema)
    assert [batch.num_rows for _, batch, _ in records] == [6, 0, 4]
    hidden_windows = {
        value for _, _, windows in records
        for _, _, _, _, _, physical, visible, valid in windows
        for value, ancestor, present in zip(physical, visible, valid, strict=True)
        if not (ancestor and present)
    }
    assert HIDDEN <= hidden_windows and all(value in canonical for value in HIDDEN)

    small_schema = pa.schema([pa.field("value", pa.binary())])
    small = pa.record_batch([pa.array([b"", None, b"\x00\xff"], pa.binary())], schema=small_schema)
    genuine = {
        "canonical": canonical,
        "schema_only": ipc_stream(schema, []),
        "zero_only": ipc_stream(schema, [batches[1]]),
        "compressed": ipc_stream(schema, batches[:1], compression="lz4"),
        "small": ipc_stream(small_schema, [small]),
    }
    last, _, windows = records[-1]
    node, _, offsets, _, _, _, _, _ = windows[0]
    authored = {
        "late_offset": IPC["BATCH"]["BATCH"]["edit_body"](canonical, last, offsets[0], "i", -1) + b"\x00",
        "late_body": canonical[:last.end - 1],
        "missing_eos": canonical[:-8],
        "trailing_byte": canonical + b"\x00",
        "noncanonical_missing_eos": original[:-8],
        "eos_without_schema": IPC["EOS"],
    }
    for label, data in ({"original": original} | genuine | authored).items():
        (folder / f"{label}.arrows").write_bytes(data)

    code, outputs = [LEAN], {}

    def output(source, view, indices, checksum, limits="{}", label=None):
        label = label or source
        fields, _, records, _, _ = IPC["observe"](original if source == "original" else genuine[source])
        selected = pa.schema([fields[index] for index in indices])
        declaration = IPC["lean_list"](map(WRITER["EVENTS"]["field_term"], selected))
        observations = IPC["lean_list"](IPC["observation"](batch, indices) for _, batch, _ in records)
        groups = [batch.select(indices).to_pylist() for _, batch, _ in records]
        code.append(f'  emit folder "{source}" "{label}" "{view}" {str(checksum).lower()} '
                    f'{limits} {declaration} {observations}')
        outputs[label] = selected, groups, checksum

    output("canonical", "identity", VIEWS["identity"], True, "{ ipc.schema.ipc.batches := 3 }")
    output("canonical", "reverse", VIEWS["reverse"], False, label="reverse")
    output("canonical", "subset", VIEWS["subset"], True, label="subset")
    output("canonical", "tail", VIEWS["tail"], True, label="binary_subset")
    output("original", "subset", VIEWS["subset"], True, label="noncanonical_subset")
    output("schema_only", "reverse", VIEWS["reverse"], True,
           "{ ipc.schema.ipc.batches := 0, parquet.tree.maxGroups := 0 }")
    output("zero_only", "identity", VIEWS["identity"], True)
    output("small", "identity", [0], False, "{ parquet.values := ⟨10, 2⟩ }")

    code.extend([
        '  let canonical ← load folder "canonical"',
        '  let original ← load folder "original"',
        '  let small ← load folder "small"',
        '  writerRefusal canonical "repeat" {} (.schema (.duplicate ["active"]))',
        '  writerRefusal canonical "empty" {} (.schema .emptyRoot)',
        '  writerRefusal canonical "identity" { parquet.tree.maxGroups := 0 } (.groupLimit 3)',
        '  writerRefusal canonical "empty" { parquet.tree.maxGroups := 0, parquet.tree.maxTotalRows := 0 } '
        '(.groupLimit 3)',
        '  writerRefusal original "identity" { parquet.tree.maxTotalRows := 0 } (.totalRowLimit 10)',
        '  writerRefusal original "identity" {} '
        '(.schema (.listElementName ["packet", "entries", "list", "élément"]))',
        '  writerRefusal original "reverse" {} (.schema (.listElementName ["tail", "list", "value"]))',
        '  writerRefusal small "identity" { parquet.values := ⟨10, 1⟩ } '
        '(.page 0 0 (.plainValues 0 .valueByteLimit))',
        '  writerRefusal small "identity" { parquet.values := ⟨9, 2⟩ } '
        '(.page 0 0 (.plainValues 0 .totalByteLimit))',
        '  openRefusal (← load folder "eos_without_schema")',
        f'  predecessors canonical {binary_decl}',
    ])

    original_fields, _, original_records, original_eos, _ = IPC["observe"](original)
    assert len(original_fields) == len(fields)
    trunc = ".envelope (.malformed .truncated)"
    cases = [
        ("late_offset", records[:2], last.start,
         f".rows (.source (.binary {node} (.offsetNegative 0 4294967295)))", ""),
        ("late_offset", records[:2], last.start, ".batchLimit", ", ipc.schema.ipc.batches := 2"),
        ("late_body", records[:2], last.start, ".batch (.body (.malformed .truncated))", ""),
        ("missing_eos", records, eos, trunc, ""),
        ("trailing_byte", records, eos, ".trailingBytes", ""),
        ("noncanonical_missing_eos", original_records, original_eos, trunc, ""),
        ("compressed", [], schema_end, ".batch (.metadata (.unsupported .compression))", ""),
    ]
    for label, prefix, offset, cause, source_cap in cases:
        code.append(f'  let input ← load folder "{label}"')
        for view, indices in VIEWS.items():
            observed = IPC["lean_list"](IPC["observation"](batch, indices) for _, batch, _ in prefix)
            code.append(f'  terminalRefusal input "{view}" {{ parquet.tree.maxGroups := 0{source_cap} }} '
                        f'(.failed {len(prefix)} {offset} ({cause})) {observed}')
    WRITER["V2"]["run_lean"](folder, "RecursiveBinaryToParquet.lean", code)

    emitted, pages, present = {}, 0, 0
    for label, (selected, groups, checksum) in outputs.items():
        wire = (folder / f"{label}.parquet").read_bytes()
        inspected, binary = WRITER["inspect"](wire, selected, groups, checksum, expected_slots(selected))
        pages += inspected
        present += binary
        assert all(value not in wire for value in HIDDEN)
        emitted[label] = fingerprint(wire)
    assert emitted["subset"] == emitted["noncanonical_subset"]
    print(f"Checked {len(emitted)} Parquet files, {pages} V1 pages, {present} present BYTE_ARRAY values, "
          f"{len(cases) * len(VIEWS)} typed terminal controls, nine writer refusals, one open refusal "
          "and both predecessor refusals")
    return {
        "producer": PRODUCER,
        "ipc_source_pin": "../arrow-recursive-binary-stream-oracle/fixtures.json#genuine_ipc/nested",
        "genuine_ipc": {name: fingerprint(data) for name, data in genuine.items()},
        "authored_ipc": {name: fingerprint(data) for name, data in authored.items()},
        "output_parquet": emitted,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--regenerate", action="store_true")
    mode.add_argument("--scaling-only", action="store_true")
    args = parser.parse_args()
    assert platform.python_implementation() == "CPython"
    assert platform.python_version() == PRODUCER["cpython"]
    assert pa.__version__ == PRODUCER["pyarrow"] and version("thrift") == PRODUCER["thrift"]
    pins = HERE / "fixtures.json"
    with tempfile.TemporaryDirectory() as path:
        folder = Path(path)
        if args.scaling_only:
            check_scaling(folder)
            return
        actual = verify(folder)
        if args.regenerate:
            pins.write_text(json.dumps(actual, indent=2) + "\n", encoding="utf-8")
        else:
            assert actual == json.loads(pins.read_text(encoding="utf-8"))
            check_scaling(folder)


if __name__ == "__main__":
    main()
