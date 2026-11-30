"""Check both mixed bridge compositions on the original pinned carriers."""

import json
from pathlib import Path
import runpy
import tempfile

import pyarrow as pa
import pyarrow.parquet as pq


HERE = Path(__file__).resolve().parent
FROM_DIR = HERE.parent / "parquet-recursive-mixed-from-ipc-oracle"
EVENTS_DIR = HERE.parent / "parquet-recursive-mixed-events-oracle"
FROM = runpy.run_path(str(FROM_DIR / "check.py"))
FORWARD = runpy.run_path(str(HERE.parent / "parquet-recursive-mixed-to-ipc-oracle/check.py"))
NATIVE, EVENTS, V2, fingerprints = (FROM[key] for key in ("NATIVE", "EVENTS", "V2", "fingerprints"))


LEAN = """
module

import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip.Defs

open Silmaril Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open RecursiveSchema.Tree.Mixed
open Arrow.RecursiveSchema (LogicalKind)
open Arrow.RecursiveSchema.Batch.Rows (Observation)
open Arrow.RecursiveSchema.Stream (Trace)
open Arrow.RecursiveSchema.Stream.Events (Signature declarations eraseBatch)

set_option maxRecDepth 8192

private def take {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError (reprStr cause))

private def view (name : String) (source : Signature LogicalKind) : Scan.Projection source :=
  let indices := List.finRange source.width
  match name with
  | "reverse" => .ofArray indices.reverse.toArray
  | "items" => .ofArray (indices.drop 2).toArray
  | "duplicate" => .ofArray (indices.take 1 ++ indices.take 1).toArray
  | "empty" => .ofArray #[]
  | _ => .id source

private def loadIpc (folder : System.FilePath) (name : String) : IO KBytes := do
  let data ← IO.FS.readBinFile (folder / (name ++ ".arrows"))
  return KBytes.ofChunks 1 data.size (data.data.toList.map UInt8.toNat)

private def loadParquet (folder : System.FilePath) (name : String) : IO Bytes := do
  return ⟨← IO.FS.readBinFile (folder / (name ++ ".parquet"))⟩

private def checkEos (carrier : KBytes) : IO Unit := do
  let trace ← take (Arrow.RecursiveSchema.Stream.readFor LogicalKind {} carrier)
  let .eos ordinal offset := trace.terminal | throw (IO.userError "expected exact EOS")
  unless ordinal = trace.batches.length ∧ offset + 8 = carrier.len do
    throw (IO.userError "returned terminal count or extent differs")

private def roundIpc (folder : System.FilePath) (label name : String) : IO Unit := do
  let original ← loadIpc folder label
  let limits : Writer.FromIpc.Limits := {}
  let native ← take (Writer.FromIpc.convert limits original true (view name))
  let returned ← take (Rows.Events.ToIpc.convert limits.parquet.schema.snapshot limits.parquet.reader {} native.bytes)
  checkEos returned
  let ⟨expected, expectedTrace⟩ ← take (Arrow.RecursiveSchema.Stream.Events.readProjectedFor
    LogicalKind {} original (view name))
  let ⟨actual, actualTrace⟩ ← take (Arrow.RecursiveSchema.Stream.Events.readFor LogicalKind {} returned)
  unless declarations actual == declarations expected &&
      actualTrace.batches.map eraseBatch == expectedTrace.batches.map eraseBatch &&
      decide (actualTrace.termination = .eos ∧ expectedTrace.termination = .eos) do
    throw (IO.userError s!"returned IPC observations differ for {label}, {name}")
  IO.FS.writeBinFile (folder / (label ++ "." ++ name ++ ".returned.arrows")) returned.toByteArray

private def roundParquet (folder : System.FilePath) (label name : String) : IO Unit := do
  let original ← loadParquet folder label
  let limits : Writer.FromIpc.Limits := {}
  let wire ← take (Rows.Events.ToIpc.convert {} {} limits.ipc original (view name))
  checkEos wire
  let returned ← take (Writer.FromIpc.convert limits wire true)
  let ⟨expected, expectedTrace⟩ ← take (Rows.Events.readProjected {} {} original (view name))
  let ⟨actual, actualTrace⟩ ← take (Rows.Events.read limits.parquet.schema.snapshot limits.parquet.reader returned.bytes)
  unless declarations actual == declarations expected &&
      actualTrace.batches.map eraseBatch == expectedTrace.batches.map eraseBatch &&
      decide (actualTrace.termination = .eos ∧ expectedTrace.termination = .eos) do
    throw (IO.userError s!"returned native observations differ for {label}, {name}")
  if name = "full" then
    let before ← take (openFile {} original)
    let after ← take (openFile limits.parquet.schema.snapshot returned.bytes)
    unless before.snapshot.groupCount = after.snapshot.groupCount do
      throw (IO.userError "returned group count differs")
    for ordinal in List.range before.snapshot.groupCount do
      let left ← take (Rows.readGroupChecked before.schema {} ordinal)
      let right ← take (Rows.readGroupChecked after.schema limits.parquet.reader ordinal)
      unless Writer.originalTraces left = Writer.originalTraces right do
        throw (IO.userError s!"returned typed slot traces differ at {ordinal}")
  IO.FS.writeBinFile (folder / (label ++ "." ++ name ++ ".returned.parquet")) returned.bytes.data

private def targetRefusal (wire : KBytes) (name : String) (wanted : Writer.Error)
    (limits : Writer.FromIpc.Limits := {}) : IO Unit := do
  let .error (.writer actual) := Writer.FromIpc.convert limits wire true (view name) |
    throw (IO.userError "expected a typed target refusal after strict EOS")
  unless actual = wanted do throw (IO.userError (reprStr actual))

private def nativeSemanticView (folder : System.FilePath) (name : String) (wanted : Writer.Error) : IO Unit := do
  let wire ← take (Rows.Events.ToIpc.convert {} {} {} (← loadParquet folder "physical_zero_group") (view name))
  checkEos wire
  targetRefusal wire "full" wanted
  IO.FS.writeBinFile (folder / ("native." ++ name ++ ".blocked.arrows")) wire.toByteArray

private def ipcSourceRefusal (input : KBytes) (name : String) (wanted : Trace LogicalKind)
    (completed : List Observation) : IO Unit := do
  let exhausted : Writer.FromIpc.Limits := { parquet.maxGroups := 0, parquet.schema.maxFileBytes := 0 }
  let .error (.terminal actual prefixBatches) := Writer.FromIpc.convert exhausted input true (view name) |
    throw (IO.userError "expected original IPC failure with exhausted writer limits")
  unless actual == wanted && prefixBatches == completed do
    throw (IO.userError "original IPC cause, offset or selected prefix differs")

private def nativeSourceRefusal (input : Bytes) (name : String) (wanted : Rows.Events.Error)
    (completed : List Observation) : IO Unit := do
  let exhausted : Arrow.RecursiveSchema.Batch.Limits := { schema.ipc.batches := 0, schema.ipc.metadataBytes := 0 }
  let .error (.readError actual prefixBatches) := Rows.Events.ToIpc.convert {} {} exhausted input (view name) |
    throw (IO.userError "expected original native failure with exhausted writer limits")
  unless actual = wanted ∧ prefixBatches == completed do
    throw (IO.userError (reprStr actual))

private def ipcBudgetRefusal (input : Bytes) : IO Unit := do
  let .error (.writer (.batchLimit 2 0)) :=
    Rows.Events.ToIpc.convert {} {} { schema.ipc.batches := 0 } input |
    throw (IO.userError "expected target batch-budget refusal on a clean native source")

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def pins(directory):
    return json.loads((directory / "fixtures.json").read_text(encoding="utf-8"))


def views(schema):
    return {"full": schema, "reverse": pa.schema(list(schema)[::-1]), "items": pa.schema([schema[2]]),
            "duplicate": pa.schema([schema[0], schema[0]]), "empty": pa.schema([])}


def ipc_inputs(folder):
    schema, groups, genuine, authored, original = FROM["fixtures"]()
    expected = pins(FROM_DIR)
    assert fingerprints(genuine) == expected["genuine_ipc"]
    assert fingerprints(authored) == expected["authored_ipc"]
    for label, wire in (genuine | authored).items():
        (folder / f"{label}.arrows").write_bytes(wire)
    return schema, groups, original


def native_inputs(folder):
    schema, accepted, groups, failures, _ = EVENTS["fixtures"]()
    expected = pins(EVENTS_DIR)
    assert fingerprints({"schema_only": accepted["schema_only"]}) == expected["genuine_parquet"]
    assert fingerprints({"physical_zero_group": accepted["physical_zero_group"]}) == expected["authored_parquet"]
    for label, wire in accepted.items():
        (folder / f"{label}.parquet").write_bytes(wire)
        opened = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
        assert opened.schema_arrow.equals(schema, check_metadata=True)
        assert [opened.read_row_group(i).to_pylist() for i in range(opened.num_row_groups)] == groups[label]
    for label, (wire, _) in failures.items():
        (folder / f"{label}.parquet").write_bytes(wire)
    return schema, groups, failures


def verify(folder):
    ipc_schema, ipc_groups, original = ipc_inputs(folder)
    native_schema, native_groups, native_failures = native_inputs(folder)
    ipc_views, native_views = views(ipc_schema), views(native_schema)
    ipc_profiles = {("mixed", name): (ipc_views[name], ipc_groups) for name in ("full", "reverse", "items")}
    ipc_profiles["schema_only", "reverse"] = ipc_views["reverse"], []
    native_profiles = {(label, name): (native_views[name], native_groups[label])
                       for label, names in {"v1": ("full",), "v2": ("full", "reverse", "items"),
                                            "physical_zero_group": ("full", "reverse"),
                                            "schema_only": ("full",)}.items()
                       for name in names}
    lines = [LEAN]
    lines += [f'  roundIpc folder "{label}" "{name}"' for label, name in ipc_profiles]
    lines += [f'  roundParquet folder "{label}" "{name}"' for label, name in native_profiles]
    lines.extend([
        '  nativeSemanticView folder "empty" (.schema .emptyRoot)',
        '  nativeSemanticView folder "duplicate" (.schema (.duplicate ["flag"]))',
        '  targetRefusal (← loadIpc folder "mixed") "empty" (.schema .emptyRoot)',
        '  targetRefusal (← loadIpc folder "mixed") "duplicate" (.schema (.duplicate ["flag"]))',
        '  targetRefusal (← loadIpc folder "mixed") "full" (.groupLimit 3) { parquet.maxGroups := 0 }',
        '  ipcBudgetRefusal (← loadParquet folder "v2")',
    ])
    for label, count, offset, cause in (
        ("late_null_count", 2, original[3][2][0].start, ".rows (.source (.nullCount 0 0 4))"),
        ("trailing", 3, original[4], ".trailingBytes"),
    ):
        trace = FROM["raw_trace"](original, count, f".failed {count} {offset} ({cause})")
        for name in ("reverse", "empty"):
            lines.append(f'  ipcSourceRefusal (← loadIpc folder "{label}") "{name}" {trace} '
                         f'{FROM["observations"](ipc_views[name], ipc_groups[:count])}')
    for label, (_, cause) in native_failures.items():
        for name in ("reverse", "empty"):
            lines.append(f'  nativeSourceRefusal (← loadParquet folder "{label}") "{name}" (.group 1 {cause}) '
                         f'{FROM["observations"](native_views[name], native_groups["v1"][:1])}')
    V2["run_lean"](folder, "MixedTreeRoundTrip.lean", lines)

    outputs_ipc = {}
    for (label, name), (schema, groups) in ipc_profiles.items():
        output_name = f"{label}.{name}.returned"
        wire = (folder / f"{output_name}.arrows").read_bytes()
        FORWARD["inspect_ipc"](wire, schema, groups)
        outputs_ipc[output_name] = wire
    for name in ("empty", "duplicate"):
        output_name = f"native.{name}.blocked"
        wire = (folder / f"{output_name}.arrows").read_bytes()
        FORWARD["inspect_ipc"](wire, native_views[name], native_groups["physical_zero_group"])
        outputs_ipc[output_name] = wire

    outputs_parquet, pages = {}, 0
    for (label, name), (schema, source_rows) in native_profiles.items():
        output_name = f"{label}.{name}.returned"
        wire = (folder / f"{output_name}.parquet").read_bytes()
        rows = [[{field.name: row[field.name] for field in schema} for row in group] for group in source_rows]
        count, _ = NATIVE["inspect"](wire, schema, rows, True, crossing_min=2, require_empty_nullable=False)
        pages += count
        outputs_parquet[output_name] = wire
    print(f"Checked {len(ipc_profiles)} IPC and {len(native_profiles)} native compositions, {pages} returned V1 pages, "
          "two IPC-only views and source and budget precedence controls")
    return {"returned_ipc": fingerprints(outputs_ipc), "returned_parquet": fingerprints(outputs_parquet)}


def main():
    with tempfile.TemporaryDirectory() as scratch:
        assert verify(Path(scratch)) == pins(HERE)


if __name__ == "__main__":
    main()
