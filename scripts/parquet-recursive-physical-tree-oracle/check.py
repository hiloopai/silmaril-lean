"""Check positional mixed physical Tree dispatch against PyArrow and wire bytes."""

import json
from pathlib import Path
import runpy
import struct
import tempfile
import zlib

import pyarrow as pa
from thrift.Thrift import TType


HERE = Path(__file__).resolve().parent
BINARY = runpy.run_path(str(HERE.parent / "parquet-recursive-byte-array-oracle/check.py"))
SCHEMA = runpy.run_path(str(HERE.parent / "parquet-recursive-schema-oracle/check.py"))
NATIVE, THRIFT, FRAMES, V2, lst, tuple_term = (
    BINARY[key] for key in ("NATIVE", "THRIFT", "FRAMES", "V2", "lst", "tuple_term")
)
ITEM_PATH = BINARY["LAYOUT"][2][0][:-1]
LAYOUT = [*BINARY["LAYOUT"],
          (ITEM_PATH + [(8, "signed")], 1, 5, (2,)),
          (ITEM_PATH + [(9, "active")], 1, 5, (2,)),
          (ITEM_PATH + [(10, "high")], 1, 4, (2,))]
KINDS = (".byteArray", ".byteArray", ".byteArray", ".int32", ".boolean", ".int64")
TAGS = (6, 6, 6, 1, 0, 2)


LEAN = """
module

import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Defs

open Silmaril.Formats Silmaril.Formats.Parquet
open RecursiveSchema.Tree.Physical
open RecursiveSchema.ListPath.Chunk (Sections State)

set_option maxRecDepth 8192

private def load (folder : System.FilePath) (label : String) : IO Bytes :=
  return ⟨← IO.FS.readBinFile (folder / (label ++ ".parquet"))⟩

private def take {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError (reprStr cause))

private inductive Value where
  | binary (bytes : List UInt8)
  | int32 (value : Int)
  | boolean (value : Bool)
  | int64 (value : Int)
  deriving DecidableEq, Repr

private def signedValue : RecursiveSchema.Chunk.Word → Value
  | .int32 value => .int32 value.toInt
  | .int64 value => .int64 value.toInt

private structure ExpectedPage where
  header : Nat
  payload : Footer.Span
  version : Nat
  sections : Sections
  start : State
  stop : State
  repetitions : List Nat
  definitions : List Nat
  values : List (Option Value)
  deriving DecidableEq

private def version (kind : Page.Kind) : Nat :=
  match kind with
  | .dataV1 _ => 1
  | .dataV2 _ => 2
  | _ => 0

private def pack (frame : Page.Frame) (sections : Sections) (start stop : State)
    (repetitions definitions : List Nat) (values : List (Option Value)) : ExpectedPage :=
  ⟨frame.header.start, frame.payload, version frame.value.kind, sections, start, stop,
    repetitions, definitions, values⟩

private def plainPages {α : Type} (convert : α → Value) (observed : RecursiveSchema.Repeated.PlainLeaf.Chunk.Observation α) :
    List ExpectedPage :=
  observed.pages.map fun page =>
    let decoded := page.decoded
    pack page.frame decoded.sections page.start decoded.after decoded.repetitions decoded.definitions
      (decoded.values.map (Option.map convert))

private def pages {snapshot : Snapshot.Checked} {width group column : Nat} {leaf : RecursiveSchema.Tree.LeafPlan Kind} :
    (carrier : Carrier snapshot width group column leaf) → carrier.Observation → List ExpectedPage
  | .byteArray .., observed => plainPages (Value.binary ∘ Bytes.toList) observed
  | .mixed _ (.boolean ..), observed => plainPages Value.boolean observed
  | .mixed _ (.signed ..), observed => observed.pages.map fun page =>
    let atoms := page.decoded.atoms
    pack page.frame page.decoded.sections page.start page.decoded.after (atoms.map (·.repetition))
      (atoms.map (·.definition)) (atoms.map (Option.map signedValue ∘ (·.word)))

private def originalSpan {snapshot : Snapshot.Checked} {width group column : Nat}
    {leaf : RecursiveSchema.Tree.LeafPlan Kind} : Carrier snapshot width group column leaf → Footer.Span
  | .byteArray _ carrier => carrier.span
  | .mixed _ (.boolean _ carrier) => carrier.span
  | .mixed _ (.signed _ carrier _) => carrier.span

private structure ExpectedLeaf where
  column : Nat
  ordinal : Nat
  path : List String
  physical : Footer.PhysicalType
  levels : Nat × Nat
  span : Footer.Span
  pages : List ExpectedPage

private def check (wire : Bytes) (group : Nat) (wanted : List ExpectedLeaf) : IO Unit := do
  let source ← take (openFile {} wire)
  unless source.schema.declarations.map (·.location.ordinal) == List.range' 1 10 do
    throw (IO.userError "wrong physical declaration preorder")
  let result ← take (readGroupLeaves source.schema {} group)
  unless result.leaves.length = wanted.length do throw (IO.userError "wrong reached width")
  for (actual, expected) in result.leaves.zip wanted do
    let leaf := actual.bound.leaf
    unless decide (actual.column = expected.column ∧ leaf.column = expected.column ∧
        leaf.path.site.location.ordinal = expected.ordinal ∧ leaf.path.site.location.path = expected.path ∧
        leaf.path.kind.physical = expected.physical ∧
        (leaf.path.maxRepetition, leaf.path.maxDefinition) = expected.levels ∧
        originalSpan actual.bound.carrier = expected.span ∧
        pages actual.bound.carrier actual.observation = expected.pages) do
      throw (IO.userError s!"wrong leaf observations at group {group}, column {actual.column}")

private def badOpen (wire : Bytes) (expected : RecursiveSchema.Repeated.Error) : IO Unit := do
  let .error actual := openFile {} wire | throw (IO.userError "expected original footer refusal")
  unless actual = expected do throw (IO.userError s!"expected {repr expected}, got {repr actual}")

private def oldProfiles (wire : Bytes) : IO Unit := do
  let expected : RecursiveSchema.Repeated.Error :=
    .original (.physical ⟨2, ["envelope", "token"]⟩ .byteArray)
  let .error mixed := RecursiveSchema.Tree.Mixed.openFile {} wire |
    throw (IO.userError "expected mixed admission refusal")
  let .error signed := RecursiveSchema.Tree.openFile {} wire |
    throw (IO.userError "expected signed admission refusal")
  unless mixed = expected ∧ signed = expected do throw (IO.userError "old typed admission changed")

private def badGroup (wire : Bytes) (group : Nat) (caps : Limits) (expected : Error) : IO Unit := do
  let source ← take (openFile {} wire)
  let .error actual := readGroupLeaves source.schema caps group |
    throw (IO.userError "expected a typed group refusal")
  unless actual = expected do throw (IO.userError s!"expected {repr expected}, got {repr actual}")

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def inputs():
    schema, groups = BINARY["inputs"]()
    outer = schema.field(0)
    items = outer.type.field(1)
    element = items.type.value_field
    child_fields = [*element.type, pa.field("active", pa.bool_()), pa.field("high", pa.int64(), nullable=False)]
    items = items.with_type(pa.list_(element.with_type(pa.struct(child_fields))))
    schema = pa.schema([outer.with_type(pa.struct([outer.type.field(0), items]))])
    for rows in groups:
        for i, row in enumerate(rows):
            envelope = row["envelope"]
            if envelope is None or not envelope["items"]:
                continue
            for j, item in enumerate(envelope["items"]):
                if item is None:
                    continue
                item["signed"] = (-(2**31) if j == 1 else 2**31 - 1) if i % 3 else None
                item["active"] = None if (i + j) % 3 == 0 else j == 1
                item["high"] = -(2**63) if j == 1 else 2**63 - 1
    return schema, groups


def trace(rows, column):
    name = LAYOUT[column][0][-1][1]
    for row in rows:
        outer = row["envelope"]
        if outer is None:
            yield 0, 0, None
        elif outer["items"] is None:
            yield 0, 1, None
        elif not outer["items"]:
            yield 0, 2, None
        else:
            for index, item in enumerate(outer["items"]):
                if item is None:
                    yield int(index > 0), 3, None
                else:
                    value = item[name]
                    yield int(index > 0), 4 + int(column != 5 and value is not None), value


def inspect_neighbor(wire, lo, hi, meta, rows, column, version):
    path, maxrep, maxdef, stops = LAYOUT[column]
    assert meta[1][1] == TAGS[column] and meta[4][1] == 0 and meta[9][1] == lo
    assert meta[6][1] == meta[7][1] == hi - lo
    assert [name.decode() for name in THRIFT["list_field"](meta, 3)] == [name for _, name in path]
    expected = list(trace(rows, column))
    slots = row_count = live = 0
    pages = []
    for at, header, body_at, body in FRAMES(wire, lo, hi):
        assert header[1][1] == (0 if version == 1 else 3)
        assert header[2][1] == header[3][1] == len(body)
        assert header[4][1] & 0xffffffff == zlib.crc32(body)
        info = header[5 if version == 1 else 8][1]
        count = info[1][1]
        assert info[2 if version == 1 else 4][1] == 0
        reps, defs, rep_bytes, def_end = BINARY["inspect_levels"](body, info, version, maxrep, maxdef, count)
        physical = defs.count(maxdef)
        payload = body[def_end:]
        if column == 4:
            assert len(payload) == (physical + 7) // 8
            raw = iter(bool(payload[i // 8] & (1 << (i % 8))) for i in range(physical))
        else:
            raw = iter(struct.unpack("<" + ("i" if column == 3 else "q") * physical, payload))
        values = [next(raw) if df == maxdef else None for df in defs]
        assert list(zip(reps, defs, values, strict=True)) == expected[slots:slots + count]
        start = slots, row_count, live
        for rep, df in zip(reps, defs, strict=True):
            reached = sum(stop < df for stop in stops)
            assert rep <= min(live, reached)
            live = reached
        slots += count
        row_count += reps.count(0)
        if version == 2:
            live = 0
        pages.append((at, body_at, body_at + len(body), rep_bytes, def_end,
                      start, (slots, row_count, live), reps, defs, values))
    assert slots == len(expected) == meta[5][1] and row_count == len(rows)
    return lo, hi, pages


def value_term(value, column):
    if value is None:
        return "none"
    if column < 3:
        return f"some (.binary {lst(map(str, value))})"
    if column == 4:
        return f"some (.boolean {str(value).lower()})"
    return f"some ({KINDS[column]} ({value}))"


def page_term(page, version, column):
    at, payload, end, rep_bytes, def_end, start, stop, reps, definitions, values = page
    sections = tuple_term((tuple_term((payload, payload + rep_bytes)),
                           tuple_term((payload + rep_bytes, payload + def_end)),
                           tuple_term((payload + def_end, end)), ".file"))
    return tuple_term((at, tuple_term((payload, end)), version, sections, tuple_term(start), tuple_term(stop),
                       lst(map(str, reps)), lst(map(str, definitions)), lst(value_term(v, column) for v in values)))


def group_term(observed, group, version):
    terms = []
    for column, (path, rep, defn, _) in enumerate(LAYOUT):
        lo, hi, pages = observed[group, column]
        terms.append(tuple_term((column, path[-1][0], json.dumps([name for _, name in path]), KINDS[column],
                                 f"({rep}, {defn})", tuple_term((lo, hi)),
                                 lst(page_term(p, version, column) for p in pages))))
    return lst(terms)


def single_leaf(value_type, value):
    return BINARY["write"](pa.schema([pa.field("x", value_type)]), [[{"x": value}]], 1)


def footer_controls(wire):
    metadata = NATIVE["metadata"](wire)
    schema = THRIFT["list_field"](metadata, 2)
    schema[7][4] = TType.STRING, b"key"
    duplicate = SCHEMA["pack"](wire, metadata)

    metadata = NATIVE["metadata"](wire)
    late_column = THRIFT["column_metadata"](metadata, 1, 2)
    late_column[3] = TType.LIST, (TType.STRING, [b"envelope", b"not-the-original-path"])
    wrong_path = SCHEMA["pack"](wire, metadata)
    return {"duplicate_path": duplicate, "wrong_path": wrong_path}


def crc_control(wire, observed, column, version):
    group = 1
    last = observed[group, column][2]
    index = len(last) - 1
    start = last[index][5]
    lo, hi = next((lo, hi) for key, _, lo, hi in V2["columns"](wire) if key == (group, column))
    at, _, body, payload = list(FRAMES(wire, lo, hi))[index]
    end = body + len(payload)
    changed = bytearray(wire)
    changed[end - 1] ^= 1
    crc, reached = zlib.crc32(wire[body:end]), zlib.crc32(changed[body:end])
    path = json.dumps([name for _, name in LAYOUT[column][0]])
    if version == 1:
        cause = f"(.checksum (.mismatch {crc} {reached}))"
    else:
        cause = f"(.v2 (.checksum (.mismatch {crc} {reached})))"
    page = f".page ⟨{group}, {column}, {path}⟩ {index} {at} {tuple_term(start)} {cause}"
    error = f"(.byteArray {column} ({page}))" if column < 3 else f"(.mixed (.signed {column} (.chunk ({page}))))"
    return bytes(changed), error


def verify(folder):
    schema, groups = inputs()
    write = BINARY["write"]
    genuine = {f"v{version}": write(schema, groups, version, column_encoding="PLAIN") for version in (1, 2)}
    genuine["snappy"] = write(schema, groups, 1, compression="SNAPPY", column_encoding="PLAIN")
    genuine["annotated"] = single_leaf(pa.string(), "opaque?")
    genuine["double"] = single_leaf(pa.float64(), 1.0)
    observed, code = {}, [LEAN]
    for version in (1, 2):
        label = f"v{version}"
        wire = genuine[label]
        result = BINARY["inspect"](wire, schema, groups, version)
        for (group, column), meta, lo, hi in V2["columns"](wire):
            if column >= 3:
                result[group, column] = inspect_neighbor(wire, lo, hi, meta, groups[group], column, version)
        observed[version] = result
        code.extend(f'  check (← load folder "{label}") {group} {group_term(result, group, version)}'
                    for group in range(len(groups)))

    authored = footer_controls(genuine["v1"])
    authored["late_binary_crc"], binary_error = crc_control(genuine["v1"], observed[1], 2, 1)
    authored["late_signed_crc"], signed_error = crc_control(genuine["v2"], observed[2], 5, 2)
    for label, version in (("late_binary_crc", 1), ("late_signed_crc", 2)):
        code.append(f'  check (← load folder "{label}") 0 {group_term(observed[version], 0, version)}')
    controls = [
        '  oldProfiles (← load folder "v1")',
        '  badOpen (← load folder "duplicate_path") (.original (.snapshot (.invalidMetadata .schema)))',
        '  badOpen (← load folder "wrong_path") (.original (.snapshot (.invalidMetadata .columns)))',
        '  badOpen (← load folder "annotated") (.annotation ⟨1, ["x"]⟩ .invalidList)',
        '  badOpen (← load folder "double") (.original (.physical ⟨1, ["x"]⟩ .double))',
        '  badGroup (← load folder "v1") 1 { rows.maxColumns := 5 } (.group (.columnLimit 1 6))',
        '  badGroup (← load folder "snappy") 1 {} (.byteArray 0 (.column ⟨1, 0, ["envelope", "token"]⟩ (.codec 1)))',
        f'  badGroup (← load folder "late_binary_crc") 1 {{}} {binary_error}',
        f'  badGroup (← load folder "late_signed_crc") 1 {{}} {signed_error}',
    ]
    for label, wire in (genuine | authored).items():
        (folder / f"{label}.parquet").write_bytes(wire)
    V2["run_lean"](folder, "RecursivePhysicalTree.lean", code + controls)
    pages = [sum(len(chunk[2]) for chunk in observed[version].values()) for version in (1, 2)]
    print(f"Checked six original columns in each of four mixed groups, {pages[0]} V1 and {pages[1]} V2 pages, "
          f"and {len(controls)} typed controls")
    return {"producer": BINARY["TREE"]["COMPILER"]["BASE"]["producer"](),
            "genuine_parquet": NATIVE["fingerprints"](genuine),
            "authored_parquet": NATIVE["fingerprints"](authored)}


def main():
    with tempfile.TemporaryDirectory() as scratch:
        pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
