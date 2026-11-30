"""Check original typed BOOLEAN paths and PLAIN pages against PyArrow and wire bytes."""

import json
from pathlib import Path
import runpy
import tempfile
import zlib

import pyarrow as pa
import pyarrow.parquet as pq


HERE = Path(__file__).resolve().parent
TREE = runpy.run_path(str(HERE.parent / "parquet-recursive-tree-rows-oracle/check.py"))
NATIVE, V2 = TREE["NATIVE"], TREE["V2"]
THRIFT, FRAMES, LEVEL, lst = (TREE[key] for key in ("THRIFT", "FRAMES", "LEVEL", "lst"))
LAYOUT = (
    (("required",), 1, 0, 0, ()),
    (("flag",), 2, 0, 1, ()),
    (("outer", "items", "list", "element", "key"), 7, 1, 4, (2,)),
    (("outer", "items", "list", "element", "enabled"), 8, 1, 5, (2,)),
)


LEAN = """
module

import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Defs

open Silmaril.Formats Silmaril.Formats.Parquet
open RecursiveSchema.Boolean
open RecursiveSchema.ListPath.Chunk (Sections State)

set_option maxRecDepth 8192

private def load (folder : System.FilePath) (label : String) : IO Bytes :=
  return ⟨← IO.FS.readBinFile (folder / (label ++ ".parquet"))⟩

private def take {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError (reprStr cause))

private structure ExpectedPage where
  header : Nat
  payload : Footer.Span
  version : Nat
  sections : Sections
  start : State
  stop : State
  repetitions : List Nat
  definitions : List Nat
  values : List (Option Bool)

private def version (kind : Page.Kind) : Nat :=
  match kind with
  | .dataV1 _ => 1
  | .dataV2 _ => 2
  | _ => 0

private def check (wire : Bytes) (column : Nat) (path : List String) (ordinal rep defn : Nat)
    (stops : List Nat) (nullable : Bool) (group : Nat) (span : Footer.Span)
    (wanted : List ExpectedPage) : IO Unit := do
  let source ← take (openFile {} wire column)
  let plan := source.binding.plan
  unless decide (plan.site.location.path = path ∧ plan.site.location.ordinal = ordinal ∧
      plan.maxRepetition = rep ∧ plan.maxDefinition = defn ∧ plan.wrappers = stops ∧
      plan.site.nullable = nullable) do
    throw (IO.userError s!"wrong original Boolean path or level plan for column {column}")
  let carrier ← take (Chunk.bind source.binding group)
  let observation ← take (Chunk.read {} carrier)
  unless decide (carrier.span = span ∧ observation.pages.length = wanted.length) do
    throw (IO.userError "wrong original chunk extent or page count")
  for (actual, expected) in observation.pages.zip wanted do
    let decoded := actual.decoded
    unless decide (actual.frame.header.start = expected.header ∧ actual.frame.payload = expected.payload ∧
        version actual.frame.value.kind = expected.version ∧ decoded.sections = expected.sections ∧
        actual.start = expected.start ∧ decoded.after = expected.stop) &&
        decoded.repetitions == expected.repetitions && decoded.definitions == expected.definitions &&
        decoded.values == expected.values do
      throw (IO.userError s!"wrong Boolean page at {actual.frame.header.start}")

private def badSchema (wire : Bytes) (column : Nat) (expected : Error) : IO Unit := do
  let .error actual := openFile {} wire column | throw (IO.userError "expected a typed schema refusal")
  unless actual = expected do throw (IO.userError (reprStr actual))

private def badBinding (wire : Bytes) (column group : Nat) (expected : Chunk.Error) : IO Unit := do
  let source ← take (openFile {} wire column)
  let .error actual := Chunk.bind source.binding group | throw (IO.userError "expected a typed binding refusal")
  unless actual = expected do throw (IO.userError (reprStr actual))

private def badChunk (wire : Bytes) (column group : Nat) (limits : Chunk.Limits)
    (expected : Chunk.Error) : IO Unit := do
  let source ← take (openFile {} wire column)
  let carrier ← take (Chunk.bind source.binding group)
  let .error actual := Chunk.read limits carrier | throw (IO.userError "expected a typed original chunk refusal")
  unless actual = expected do throw (IO.userError s!"expected {repr expected}, got {repr actual}")

private def oldReader (wire : Bytes) : IO Unit := do
  let .error (.original (.physical location .boolean)) := RecursiveSchema.Tree.openFile {} wire |
    throw (IO.userError "the signed profile must retain its original typed Boolean refusal")
  unless location.ordinal = 1 ∧ location.path = ["required"] do
    throw (IO.userError "wrong original typed Boolean refusal")

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def boolean(value):
    if value is None:
        return "none"
    return "some true" if value else "some false"


def schema_and_groups():
    element = pa.struct([
        pa.field("key", pa.bool_(), nullable=False),
        pa.field("enabled", pa.bool_()),
        pa.field("low", pa.int32()),
        pa.field("high", pa.int64(), nullable=False),
    ])
    items = pa.list_(pa.field("element", element))
    schema = pa.schema([
        pa.field("required", pa.bool_(), nullable=False),
        pa.field("flag", pa.bool_()),
        pa.field("outer", pa.struct([pa.field("items", items)])),
    ])

    def item(index):
        return {"key": bool(index & 1), "enabled": None if index % 5 == 0 else bool(index % 3),
                "low": None if index % 7 == 0 else index - 15, "high": 2**63 - 1 - index}

    def row(index):
        if index % 17 == 0:
            outer = None
        elif index % 17 == 1:
            outer = {"items": None}
        elif index % 17 == 2:
            outer = {"items": []}
        else:
            leaf = item(index)
            outer = {"items": [None, leaf, item(index + 2)] if index % 7 == 0 else [leaf, item(index + 1)]}
        return {"required": bool(index & 1), "flag": None if index % 6 == 0 else bool(index % 4), "outer": outer}

    return schema, [[row(i) for i in range(29)], [row(i) for i in range(29, 56)]]


def write(schema, groups, version, *, compression="NONE", default_encoding=False):
    sink = pa.BufferOutputStream()
    with pq.ParquetWriter(sink, schema, compression=compression, use_dictionary=False,
                          column_encoding=None if default_encoding else "PLAIN", data_page_version=f"{version}.0",
                          write_page_checksum=True, store_schema=False, use_compliant_nested_type=False,
                          max_rows_per_page=14, write_batch_size=1) as writer:
        for group in groups:
            writer.write_table(pa.Table.from_pylist(group, schema=schema))
    return sink.getvalue().to_pybytes()


def expected_trace(rows, column):
    name = LAYOUT[column][0][-1]
    for row in rows:
        if column < 2:
            value = row[name]
            yield 0, (1 if column == 1 and value is not None else 0), value
            continue
        outer = row["outer"]
        if outer is None:
            yield 0, 0, None
        elif outer["items"] is None:
            yield 0, 1, None
        elif not outer["items"]:
            yield 0, 2, None
        else:
            for i, item in enumerate(outer["items"]):
                if item is None:
                    yield int(i > 0), 3, None
                else:
                    value = item[name]
                    yield int(i > 0), 4 + int(column == 3 and value is not None), value


def inspect(wire, schema, groups, version):
    parquet = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
    assert parquet.schema_arrow.equals(schema, check_metadata=True)
    assert [parquet.read_row_group(i).to_pylist() for i in range(parquet.num_row_groups)] == groups
    assert [parquet.schema.column(i).physical_type for i in range(6)] == ["BOOLEAN"] * 4 + ["INT32", "INT64"]
    result, crossings = {}, 0
    for (group, column), meta, lo, hi in V2["columns"](wire):
        if column >= len(LAYOUT):
            continue
        path, _, maxrep, maxdef, stops = LAYOUT[column]
        assert [piece.decode() for piece in THRIFT["list_field"](meta, 3)] == list(path)
        assert meta[1][1] == 0 and meta[4][1] == 0 and meta[9][1] == lo
        assert meta[6][1] == meta[7][1] == hi - lo
        leaf = parquet.schema.column(column)
        assert (leaf.max_repetition_level, leaf.max_definition_level) == (maxrep, maxdef)
        expected = list(expected_trace(groups[group], column))
        pages, slots, rows, live = [], 0, 0, 0
        for at, header, body_at, body in FRAMES(wire, lo, hi):
            assert header[1][1] == (0 if version == 1 else 3)
            assert header[2][1] == header[3][1] == len(body)
            assert header[4][1] & 0xffffffff == zlib.crc32(body)
            info = header[5 if version == 1 else 8][1]
            count = info[1][1]
            assert info[2 if version == 1 else 4][1] == 0
            if version == 1:
                reps, after_reps = LEVEL(body, maxrep, count) if maxrep else ([0] * count, body)
                defs, suffix = LEVEL(after_reps, maxdef, count) if maxdef else ([0] * count, after_reps)
                rep_bytes, def_end = len(body) - len(after_reps), len(body) - len(suffix)
            else:
                rep_bytes, def_bytes = info[6][1], info[5][1]
                def_end = rep_bytes + def_bytes
                assert maxrep or rep_bytes == 0
                assert maxdef or def_bytes == 0
                reps = V2["HYBRID"](body[:rep_bytes], maxrep.bit_length(), count) if maxrep else [0] * count
                defs = V2["HYBRID"](body[rep_bytes:def_end], maxdef.bit_length(), count) if maxdef else [0] * count
                suffix = body[def_end:]
                assert not reps or reps[0] == 0
                assert reps.count(0) == info[3][1] and count - defs.count(maxdef) == info[2][1]
            physical = defs.count(maxdef)
            assert len(suffix) == (physical + 7) // 8
            crossings += physical > 8
            bits = iter(bool(suffix[n // 8] & (1 << (n % 8))) for n in range(physical))
            values = [next(bits) if df == maxdef else None for df in defs]
            assert list(zip(reps, defs, values, strict=True)) == expected[slots:slots + count]
            start = slots, rows, live
            for rep, df in zip(reps, defs, strict=True):
                reached = sum(stop < df for stop in stops)
                assert rep <= min(live, reached)
                live = reached
            slots += count
            rows += reps.count(0)
            if version == 2:
                live = 0
            pages.append((at, body_at, body_at + len(body), rep_bytes, def_end,
                          start, (slots, rows, live), reps, defs, values))
        assert slots == len(expected) == meta[5][1] and rows == len(groups[group])
        result[group, column] = (lo, hi, pages)
    assert crossings >= 4
    return result, crossings


def tuple_term(values):
    return "⟨" + ", ".join(map(str, values)) + "⟩"


def page_term(page, version):
    at, payload, end, rep_bytes, def_end, start, stop, reps, definitions, values = page
    span = tuple_term((payload, end))
    sections = tuple_term((tuple_term((payload, payload + rep_bytes)),
                           tuple_term((payload + rep_bytes, payload + def_end)),
                           tuple_term((payload + def_end, end)), ".file"))
    return tuple_term((at, span, version, sections, tuple_term(start), tuple_term(stop),
                       lst(map(str, reps)), lst(map(str, definitions)), lst(map(boolean, values))))


def address(group, column):
    return tuple_term((group, column, json.dumps(LAYOUT[column][0])))


def verify(folder):
    schema, groups = schema_and_groups()
    genuine = {f"v{version}": write(schema, groups, version) for version in (1, 2)}
    genuine["snappy"] = write(schema, groups, 1, compression="SNAPPY")
    genuine["rle_v2"] = write(schema, groups, 2, default_encoding=True)
    code, counts, crossings = [LEAN], {}, 0
    checked = {}
    for version in (1, 2):
        label = f"v{version}"
        checked[label], crossed = inspect(genuine[label], schema, groups, version)
        counts[label] = sum(len(pages) for _, _, pages in checked[label].values())
        crossings += crossed
        for (group, column), (lo, hi, pages) in checked[label].items():
            path, ordinal, maxrep, maxdef, stops = LAYOUT[column]
            nullable = str(column in (1, 3)).lower()
            page_list = lst(page_term(page, version) for page in pages)
            code.append(f'  check (← load folder "{label}") {column} {json.dumps(path)} {ordinal} {maxrep} '
                        f'{maxdef} {lst(map(str, stops))} {nullable} {group} ⟨{lo}, {hi}⟩ {page_list}')

    old = genuine["v1"]
    late = (1, 3)
    lo, hi, pages = checked["v1"][late]
    at, body_at, _, _, _, start, *_ = pages[-1]
    assert len(pages) > 1
    damaged = bytearray(old)
    damaged[body_at] ^= 1
    _, _, _, body = list(FRAMES(old, lo, hi))[-1]
    corrupted = bytes(damaged[body_at:body_at + len(body)])
    crc = zlib.crc32(body)
    computed = zlib.crc32(corrupted)
    authored = {"late_crc": bytes(damaged)}

    chunks = NATIVE["raw_chunks"](old)
    header, body = NATIVE["TWO"]["header_body"](chunks[late][-1])
    too_long = V2["encode"](header, body + b"\0", resize=True)
    authored["late_trailing"] = NATIVE["repack"](old, chunks | {late: [*chunks[late][:-1], too_long]})
    late_lo, late_hi = next((start, stop) for key, _, start, stop in V2["columns"](authored["late_trailing"]) if key == late)
    trailing_at = list(FRAMES(authored["late_trailing"], late_lo, late_hi))[-1][0]

    group, column = late
    addr = address(group, column)
    state = tuple_term(start)
    good_lo, good_hi, _ = checked["v1"][group, column]
    controls = [
        '  oldReader (← load folder "v1")',
        '  badSchema (← load folder "v1") 4 (.physical 4 .int32)',
        '  badSchema (← load folder "v1") 5 (.physical 5 .int64)',
        '  badSchema (← load folder "v2") 6 (.column 6)',
        f'  badBinding (← load folder "snappy") {column} {group} (.column {addr} (.codec 1))',
        f'  badBinding (← load folder "rle_v2") {column} {group} (.column {addr} (.encodings [3]))',
        f'  badChunk (← load folder "v1") {column} {group} {{ maxSlots := 0 }} '
        f'(.chunk {addr} ⟨{good_lo}, {good_hi}⟩ .slotLimit)',
        f'  badChunk (← load folder "v1") {column} {group} {{ maxChunkBytes := 0 }} '
        f'(.chunk {addr} ⟨{good_lo}, {good_hi}⟩ .chunkLimit)',
        f'  badChunk (← load folder "late_crc") {column} {group} {{}} '
        f'(.page {addr} {len(pages)-1} {at} {state} (.checksum (.mismatch {crc} {computed})))',
        f'  badChunk (← load folder "late_trailing") {column} {group} {{}} '
        f'(.page {addr} {len(pages)-1} {trailing_at} {state} (.plain .trailingBytes))',
    ]
    for label, wire in (genuine | authored).items():
        (folder / f"{label}.parquet").write_bytes(wire)
    V2["run_lean"](folder, "RecursiveBoolean.lean", code + controls)
    print(f"Checked {counts['v1']} original V1 and {counts['v2']} V2 Boolean pages, "
          f"{crossings} crossing one packed byte, and {len(controls)} typed controls")
    return {"producer": TREE["COMPILER"]["BASE"]["producer"](),
            "genuine_parquet": NATIVE["fingerprints"](genuine),
            "authored_parquet": NATIVE["fingerprints"](authored)}


def main():
    pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as scratch:
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
