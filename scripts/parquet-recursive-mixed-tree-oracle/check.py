"""Check typed mixed leaf order, physical paths and original PLAIN V1/V2 pages."""

import json
from pathlib import Path
import runpy
import struct
import tempfile
import zlib

import pyarrow as pa
import pyarrow.parquet as pq


HERE = Path(__file__).resolve().parent
BOOL = runpy.run_path(str(HERE.parent / "parquet-recursive-boolean-oracle/check.py"))
V2, TREE, NATIVE, FRAMES, LEVEL, lst = (BOOL[key] for key in ("V2", "TREE", "NATIVE", "FRAMES", "LEVEL", "lst"))
LAYOUT = (
    (("flag",), 1, 0, 0, (), "boolean", False),
    (("counter",), 2, 0, 1, (), "int64", True),
    (("items", "list", "element", "key"), 6, 1, 3, (1,), "boolean", False),
    (("items", "list", "element", "code"), 7, 1, 4, (1,), "int32", True),
    (("items", "list", "element", "flags", "list", "bit"), 10, 2, 5, (1, 4), "boolean", False),
    (("items", "list", "element", "scores", "list", "score"), 13, 2, 5, (1, 3), "int64", True),
)


LEAN = """
module

import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Defs

open Silmaril.Formats Silmaril.Formats.Parquet
open RecursiveSchema.Tree.Mixed

set_option maxRecDepth 8192

private inductive Value where
  | bit (value : Bool)
  | int32 (value : Int32)
  | int64 (value : Int64)
  deriving BEq

private def signed : RecursiveSchema.Chunk.Word → Value
  | .int32 value => .int32 value
  | .int64 value => .int64 value

private structure ExpectedPage where
  header : Nat
  payload : Footer.Span
  repetitions : List Nat
  definitions : List Nat
  values : List (Option Value)

private structure ExpectedLeaf where
  path : List String
  ordinal : Nat
  kind : Kind
  nullable : Bool
  repetitions : Nat
  definitions : Nat
  stops : List Nat
  span : Footer.Span
  pages : List ExpectedPage

private def load (folder : System.FilePath) (label : String) : IO Bytes :=
  return ⟨← IO.FS.readBinFile (folder / (label ++ ".parquet"))⟩

private def take {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError (reprStr cause))

private def checkPage (frame : Page.Frame) (reps defs : List Nat) (values : List (Option Value))
    (expected : ExpectedPage) : IO Unit := do
  unless frame.header.start = expected.header ∧ frame.payload = expected.payload do
    throw (IO.userError "changed original page byte coordinates")
  unless reps == expected.repetitions && defs == expected.definitions && values == expected.values do
    throw (IO.userError s!"changed original typed slots at byte {frame.header.start}")

private def checkOriginal {snapshot : Snapshot.Checked}
    {width group column : Nat} {leaf : RecursiveSchema.Tree.LeafPlan Kind}
    (carrier : Carrier snapshot width group column leaf) (obs : carrier.Observation)
    (expected : ExpectedLeaf) : IO Unit :=
  match carrier, obs with
  | .signed _ original _, actual => do
    unless original.span = expected.span ∧ actual.pages.length = expected.pages.length do
      throw (IO.userError "changed signed chunk extent")
    for (page, wanted) in actual.pages.zip expected.pages do
      checkPage page.frame (page.decoded.atoms.map (·.repetition)) (page.decoded.atoms.map (·.definition))
        (page.decoded.atoms.map fun slot => slot.word.map signed) wanted
  | .boolean _ original, actual => do
    unless original.span = expected.span ∧ actual.pages.length = expected.pages.length do
      throw (IO.userError "changed Boolean chunk extent")
    for (page, wanted) in actual.pages.zip expected.pages do
      checkPage page.frame page.decoded.repetitions page.decoded.definitions
        (page.decoded.values.map (·.map Value.bit)) wanted

private def checkGroup (wire : Bytes) (group : Nat) (expected : List ExpectedLeaf) : IO Unit := do
  let source ← take (openFile {} wire)
  let observation ← take (readGroupLeaves source.schema {} group)
  unless observation.leaves.length = expected.length do throw (IO.userError "incorrect leaf count")
  for ((read, wanted), column) in (observation.leaves.zip expected).zipIdx do
    let plan := read.bound.leaf.path
    unless decide (read.column = column ∧ read.bound.leaf.column = column ∧
        plan.site.location.path = wanted.path ∧ plan.site.location.ordinal = wanted.ordinal ∧
        plan.site.nullable = wanted.nullable ∧ plan.kind = wanted.kind ∧
        plan.maxDefinition = wanted.definitions ∧ plan.maxRepetition = wanted.repetitions ∧
        plan.repeated.map (·.emptyLevel) = wanted.stops) do
      throw (IO.userError s!"changed original declaration at column {column}")
    checkOriginal read.bound.carrier read.observation wanted

private def badGroup (wire : Bytes) (group : Nat) (limits : RecursiveSchema.Tree.Rows.Limits)
    (expected : Error) : IO Unit := do
  let source ← take (openFile {} wire)
  let .error actual := readGroupLeaves source.schema limits group | throw (IO.userError "expected group refusal")
  unless actual = expected do throw (IO.userError s!"expected {repr expected}, got {repr actual}")

private def unsupported (wire : Bytes) : IO Unit := do
  let .error (.original (.physical site .double)) := openFile {} wire |
    throw (IO.userError "expected typed mixed declaration refusal")
  unless site.ordinal = 2 ∧ site.path = ["counter"] do throw (IO.userError "wrong declaration refusal site")

private def signedLegacy (wire : Bytes) : IO Unit := do
  let .error (.original (.physical site .boolean)) := RecursiveSchema.Tree.openFile {} wire |
    throw (IO.userError "expected original signed declaration refusal")
  unless site.ordinal = 1 ∧ site.path = ["flag"] do throw (IO.userError "wrong signed declaration refusal site")

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def schema_and_rows():
    element = pa.struct([
        pa.field("key", pa.bool_(), nullable=False),
        pa.field("code", pa.int32()),
        pa.field("flags", pa.list_(pa.field("bit", pa.bool_(), nullable=False))),
        pa.field("scores", pa.list_(pa.field("score", pa.int64())), nullable=False),
    ])
    schema = pa.schema([
        pa.field("flag", pa.bool_(), nullable=False),
        pa.field("counter", pa.int64()),
        pa.field("items", pa.list_(pa.field("element", element))),
    ])

    def item(i):
        return {"key": bool(i % 2), "code": None if i % 3 == 0 else (-2**31 if i % 2 else 2**31 - 1),
                "flags": None if i % 5 == 0 else [bool(j % 3) for j in range(i % 4)],
                "scores": [None, -2**63, 2**63 - 1][:i % 3 + int(i % 2 == 0)]}

    rows = [
        {"flag": bool(i % 2), "counter": None if i % 4 == 0 else -i,
         "items": None if i % 11 == 0 else [] if i % 11 == 1 else
         [None, item(i), item(i + 1)] if i % 6 == 0 else [item(i + 1), item(i + 3)]}
        for i in range(34)
    ]
    return schema, [rows[:17], rows[17:]]


def trace(rows, column):
    for row in rows:
        if column < 2:
            value = row[LAYOUT[column][0][0]]
            yield 0, int(column == 1 and value is not None), value
            continue
        items = row["items"]
        if items is None:
            yield 0, 0, None
        elif not items:
            yield 0, 1, None
        else:
            for index, item in enumerate(items):
                rep = int(index > 0)
                if item is None:
                    yield rep, 2, None
                elif column <= 3:
                    value = item[LAYOUT[column][0][-1]]
                    yield rep, 3 + int(column == 3 and value is not None), value
                else:
                    values = item["flags" if column == 4 else "scores"]
                    if values is None:
                        yield rep, 3, None
                    elif not values:
                        yield rep, 4 if column == 4 else 3, None
                    else:
                        for j, value in enumerate(values):
                            yield rep if j == 0 else 2, 5 if value is not None else 4, value


def value_term(value, kind):
    if value is None:
        return "none"
    if kind == "boolean":
        return f"some (.bit {str(value).lower()})"
    return f"some (.{kind} ({value}))"


def inspect_page(frame, version, maxrep, maxdef, kind, expected):
    at, header, body_at, body = frame
    assert header[1][1] == (0 if version == 1 else 3)
    assert header[4][1] & 0xffffffff == zlib.crc32(body)
    info = header[5 if version == 1 else 8][1]
    assert info[2 if version == 1 else 4][1] == 0
    count = info[1][1]
    if version == 1:
        reps, rest = LEVEL(body, maxrep, count) if maxrep else ([0] * count, body)
        defs, values = LEVEL(rest, maxdef, count) if maxdef else ([0] * count, rest)
    else:
        rep_bytes, def_bytes = info[6][1], info[5][1]
        assert maxrep or rep_bytes == 0
        assert maxdef or def_bytes == 0
        reps = V2["HYBRID"](body[:rep_bytes], maxrep.bit_length(), count) if maxrep else [0] * count
        defs = V2["HYBRID"](body[rep_bytes:rep_bytes + def_bytes], maxdef.bit_length(), count) if maxdef else [0] * count
        values = body[rep_bytes + def_bytes:]
        assert reps.count(0) == info[3][1] and count - defs.count(maxdef) == info[2][1]
    present = defs.count(maxdef)
    if kind == "boolean":
        assert len(values) == (present + 7) // 8
        words = (bool(values[i // 8] & (1 << (i % 8))) for i in range(present))
    else:
        assert len(values) == present * (4 if kind == "int32" else 8)
        words = (val for val, in struct.iter_unpack("<i" if kind == "int32" else "<q", values))
    slots = [next(words) if df == maxdef else None for df in defs]
    assert list(zip(reps, defs, slots, strict=True)) == expected[:count]
    return count, f"⟨{at}, ⟨{body_at}, {body_at + len(body)}⟩, {lst(map(str, reps))}, {lst(map(str, defs))}, {lst(value_term(val, kind) for val in slots)}⟩"


def inspect(wire, schema, groups, version):
    parquet = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
    assert parquet.schema_arrow.equals(schema, check_metadata=True)
    assert [parquet.read_row_group(i).to_pylist() for i in range(parquet.num_row_groups)] == groups
    assert parquet.metadata.num_columns == len(LAYOUT)
    inspected = [[] for _ in groups]
    total_pages, slot_totals = 0, [0] * len(groups)
    for (group, column), meta, lo, hi in V2["columns"](wire):
        path, ordinal, maxrep, maxdef, stops, kind, nullable = LAYOUT[column]
        original = parquet.schema.column(column)
        assert (original.path, original.physical_type, original.max_repetition_level, original.max_definition_level) == (
            ".".join(path), kind.upper(), maxrep, maxdef)
        expected = list(trace(groups[group], column))
        pages, offset = [], 0
        for frame in FRAMES(wire, lo, hi):
            count, page = inspect_page(frame, version, maxrep, maxdef, kind, expected[offset:])
            offset += count
            pages.append(page)
        assert offset == len(expected) == meta[5][1]
        slot_totals[group] += offset
        total_pages += len(pages)
        type_term = ".boolean" if kind == "boolean" else f"(.signed .{kind})"
        inspected[group].append(f"⟨{json.dumps(path)}, {ordinal}, {type_term}, {str(nullable).lower()}, "
                                f"{maxrep}, {maxdef}, {lst(map(str, stops))}, ⟨{lo}, {hi}⟩, {lst(pages)}⟩")
    return inspected, total_pages, slot_totals


def verify(folder):
    schema, groups = schema_and_rows()
    write = BOOL["write"]
    genuine = {f"v{version}": write(schema, groups, version) for version in (1, 2)}
    genuine["double"] = write(schema.set(1, pa.field("counter", pa.float64())), groups, 2)
    code, total = [LEAN], 0
    for version in (1, 2):
        label = f"v{version}"
        observations, pages, totals = inspect(genuine[label], schema, groups, version)
        total += pages
        for group, leaves in enumerate(observations):
            code.append(f'  checkGroup (← load folder "{label}") {group} {lst(leaves)}')

    # Damage a later group's original Boolean payload. Framing and footer
    # positions still identify the original reached page before decoding.
    group, column = 1, 4
    source = genuine["v2"]
    lo, hi = next((lo, hi) for key, _, lo, hi in V2["columns"](source) if key == (group, column))
    at, _, body_at, body = next(FRAMES(source, lo, hi))
    damaged = bytearray(source)
    damaged[body_at] ^= 1
    crc, changed = zlib.crc32(body), zlib.crc32(damaged[body_at:body_at + len(body)])
    authored = {"late_boolean_crc": bytes(damaged)}
    path = json.dumps(LAYOUT[column][0])
    controls = [
        '  unsupported (← load folder "double")',
        '  signedLegacy (← load folder "v1")',
        '  badGroup (← load folder "v1") 1 { maxColumns := 5 } (.group (.columnLimit 1 6))',
        f'  badGroup (← load folder "v2") 1 {{ maxSlots := 0 }} (.group (.slotLimit 1 {totals[1]}))',
        f'  badGroup (← load folder "late_boolean_crc") {group} {{}} '
        f'(.boolean {column} (.page ⟨{group}, {column}, {path}⟩ 0 {at} ⟨0, 0, 0⟩ '
        f'(.v2 (.checksum (.mismatch {crc} {changed})))))',
    ]
    for label, wire in (genuine | authored).items():
        (folder / f"{label}.parquet").write_bytes(wire)
    V2["run_lean"](folder, "MixedTreeLeaves.lean", code + controls)
    print(f"Checked both genuine mixed carriers, four original groups, {total} V1/V2 pages and {len(controls)} typed controls")
    return {"producer": TREE["COMPILER"]["BASE"]["producer"](),
            "genuine_parquet": NATIVE["fingerprints"](genuine),
            "authored_parquet": NATIVE["fingerprints"](authored)}


def main():
    pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as scratch:
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
