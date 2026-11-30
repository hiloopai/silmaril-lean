"""Check nested opaque Parquet BYTE_ARRAY against PyArrow and independent wire observations."""

import json
from pathlib import Path
import runpy
import struct
import tempfile
import zlib

import pyarrow as pa
import pyarrow.parquet as pq


HERE = Path(__file__).resolve().parent
BOOLEAN = runpy.run_path(str(HERE.parent / "parquet-recursive-boolean-oracle/check.py"))
TREE, NATIVE, V2, THRIFT, FRAMES, LEVEL, lst, tuple_term = (
    BOOLEAN[key] for key in ("TREE", "NATIVE", "V2", "THRIFT", "FRAMES", "LEVEL", "lst", "tuple_term")
)
LAYOUT = (
    ([(1, "envelope"), (2, "token")], 0, 2, ()),
    ([(1, "envelope"), (3, "items"), (4, "list"), (5, "element"), (6, "key")], 1, 4, (2,)),
    ([(1, "envelope"), (3, "items"), (4, "list"), (5, "element"), (7, "payload")], 1, 5, (2,)),
)


LEAN = """
module

import Silmaril.Formats.Parquet.RecursiveSchema.ByteArray.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.ByteArray.Defs

open Silmaril.Formats Silmaril.Formats.Parquet
open RecursiveSchema.ByteArray
open RecursiveSchema.Repeated.PlainLeaf (Path Error Plan)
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
  values : List (Option (List UInt8))

private def version (kind : Page.Kind) : Nat :=
  match kind with
  | .dataV1 _ => 1
  | .dataV2 _ => 2
  | _ => 0

private def check (wire : Bytes) (column : Nat) (path : Path) (rep defn : Nat) (stops : List Nat)
    (group : Nat) (span : Footer.Span) (wanted : List ExpectedPage) : IO Unit := do
  let source ← take (openFile {} wire column)
  let plan := source.binding.plan
  unless decide (source.binding.path = path ∧ plan.site.location.path = path.map Prod.snd ∧
      plan.site.location.ordinal = path.getLast!.1 ∧
      plan.maxRepetition = rep ∧ plan.maxDefinition = defn ∧ plan.wrappers = stops) do
    throw (IO.userError s!"wrong original binary path or level plan for column {column}")
  let carrier ← take (bind source.binding group)
  let observation ← take (read {} carrier)
  unless decide (carrier.span = span ∧ observation.pages.length = wanted.length) do
    throw (IO.userError "wrong original chunk extent or page count")
  for (actual, expected) in observation.pages.zip wanted do
    let decoded := actual.decoded
    unless decide (actual.frame.header.start = expected.header ∧ actual.frame.payload = expected.payload ∧
        version actual.frame.value.kind = expected.version ∧ decoded.sections = expected.sections ∧
        actual.start = expected.start ∧ decoded.after = expected.stop) &&
        decoded.repetitions == expected.repetitions && decoded.definitions == expected.definitions &&
        decoded.values.map (Option.map Bytes.toList) == expected.values do
      throw (IO.userError s!"wrong opaque page at {actual.frame.header.start}")

private def badSchema (wire : Bytes) (column : Nat) (expected : Error) : IO Unit := do
  let .error actual := openFile {} wire column | throw (IO.userError "expected typed schema refusal")
  unless actual = expected do throw (IO.userError (reprStr actual))

private def badBinding (wire : Bytes) (column group : Nat)
    (expected : RecursiveSchema.Repeated.PlainLeaf.Chunk.Error) : IO Unit := do
  let source ← take (openFile {} wire column)
  let .error actual := bind source.binding group | throw (IO.userError "expected typed binding refusal")
  unless actual = expected do throw (IO.userError (reprStr actual))

private def badChunk (wire : Bytes) (column group : Nat) (limits : Limits)
    (expected : RecursiveSchema.Repeated.PlainLeaf.Chunk.Error) : IO Unit := do
  let source ← take (openFile {} wire column)
  let carrier ← take (bind source.binding group)
  let .error actual := read limits carrier | throw (IO.userError "expected typed chunk refusal")
  unless actual = expected do throw (IO.userError s!"expected {repr expected}, got {repr actual}")

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def inputs():
    item_type = pa.struct([
        pa.field("key", pa.binary(), nullable=False),
        pa.field("payload", pa.binary()),
        pa.field("signed", pa.int32()),
    ])
    schema = pa.schema([pa.field("envelope", pa.struct([
        pa.field("token", pa.binary()),
        pa.field("items", pa.list_(pa.field("element", item_type))),
    ]))])

    def row(index):
        if index % 11 == 0:
            return {"envelope": None}
        if index % 11 == 1:
            items = None
        elif index % 11 == 2:
            items = []
        else:
            items = [
                None,
                {"key": b"", "payload": None if index % 2 else b"", "signed": -index},
                {"key": bytes([255, index]), "payload": b"\x00\x80" * (index % 4 + 1), "signed": index},
            ]
        token = [None, b"", bytes([0, 255, index])][index % 3]
        return {"envelope": {"token": token, "items": items}}

    return schema, [[row(i) for i in range(12)], [row(i) for i in range(12, 23)]]


def write(schema, groups, version, *, compression="NONE", use_dictionary=False, column_encoding=None):
    sink = pa.BufferOutputStream()
    with pq.ParquetWriter(sink, schema, compression=compression, use_dictionary=use_dictionary,
                          data_page_version=f"{version}.0", column_encoding=column_encoding, write_statistics=False,
                          write_page_checksum=True, store_schema=False, use_compliant_nested_type=False,
                          max_rows_per_page=5, write_batch_size=1) as writer:
        for group in groups:
            writer.write_table(pa.Table.from_pylist(group, schema=schema))
    return sink.getvalue().to_pybytes()


def expected_trace(rows, column):
    name = LAYOUT[column][0][-1][1]
    for row in rows:
        envelope = row["envelope"]
        if envelope is None:
            yield 0, 0, None
        elif column == 0:
            token = envelope[name]
            yield 0, 1 + int(token is not None), token
        elif envelope["items"] is None:
            yield 0, 1, None
        elif not envelope["items"]:
            yield 0, 2, None
        else:
            for index, item in enumerate(envelope["items"]):
                if item is None:
                    yield int(index > 0), 3, None
                else:
                    value = item[name]
                    yield int(index > 0), 4 + int(column == 2 and value is not None), value


def inspect_levels(body, info, version, rep, defn, count):
    if version == 1:
        assert info[3][1] == info[4][1] == 3
        reps, after = LEVEL(body, rep, count) if rep else ([0] * count, body)
        defs, suffix = LEVEL(after, defn, count)
        return reps, defs, len(body) - len(after), len(body) - len(suffix)
    rep_bytes, def_bytes = info[6][1], info[5][1]
    def_end = rep_bytes + def_bytes
    assert rep or rep_bytes == 0
    reps = V2["HYBRID"](body[:rep_bytes], rep.bit_length(), count) if rep else [0] * count
    defs = V2["HYBRID"](body[rep_bytes:def_end], defn.bit_length(), count)
    assert reps and reps[0] == 0
    assert reps.count(0) == info[3][1] and count - defs.count(defn) == info[2][1]
    return reps, defs, rep_bytes, def_end


def inspect_values(suffix, definitions, defined_level):
    values, offset = [], 0
    for level in definitions:
        if level != defined_level:
            values.append(None)
            continue
        size, = struct.unpack_from("<i", suffix, offset)
        offset += 4
        assert 0 <= size <= len(suffix) - offset
        values.append(suffix[offset:offset + size])
        offset += size
    assert offset == len(suffix)
    return values


def inspect(wire, schema, groups, version):
    parquet = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
    assert parquet.schema_arrow.equals(schema, check_metadata=True)
    assert [parquet.read_row_group(i).to_pylist() for i in range(parquet.num_row_groups)] == groups
    result = {}
    for (group, column), meta, lo, hi in V2["columns"](wire):
        if column >= len(LAYOUT):
            continue
        path, maxrep, maxdef, stops = LAYOUT[column]
        assert [piece.decode() for piece in THRIFT["list_field"](meta, 3)] == [name for _, name in path]
        assert meta[1][1] == 6 and meta[4][1] == 0 and meta[9][1] == lo
        assert meta[6][1] == meta[7][1] == hi - lo
        leaf = parquet.schema.column(column)
        assert leaf.physical_type == "BYTE_ARRAY"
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
            reps, defs, rep_bytes, def_end = inspect_levels(body, info, version, maxrep, maxdef, count)
            values = inspect_values(body[def_end:], defs, maxdef)
            assert list(zip(reps, defs, values, strict=True)) == expected[slots:slots + count]
            start = slots, rows, live
            for rep, definition in zip(reps, defs, strict=True):
                reached = sum(stop < definition for stop in stops)
                assert rep <= min(live, reached)
                live = reached
            slots += count
            rows += reps.count(0)
            if version == 2:
                live = 0
            pages.append((at, body_at, body_at + len(body), rep_bytes, def_end,
                          start, (slots, rows, live), reps, defs, values))
        assert slots == len(expected) == meta[5][1] and rows == len(groups[group])
        assert len(pages) > 1
        result[group, column] = lo, hi, pages
    assert len(result) == len(groups) * len(LAYOUT)
    return result


def value_term(value):
    return "none" if value is None else "some " + lst(map(str, value))


def page_term(page, version):
    at, payload, end, rep_bytes, def_end, start, stop, reps, definitions, values = page
    span = tuple_term((payload, end))
    sections = tuple_term((tuple_term((payload, payload + rep_bytes)),
                           tuple_term((payload + rep_bytes, payload + def_end)),
                           tuple_term((payload + def_end, end)), ".file"))
    return tuple_term((at, span, version, sections, tuple_term(start), tuple_term(stop),
                       lst(map(str, reps)), lst(map(str, definitions)), lst(map(value_term, values))))


def verify(folder):
    schema, groups = inputs()
    genuine = {f"v{version}": write(schema, groups, version) for version in (1, 2)}
    genuine["snappy"] = write(schema, groups, 1, compression="SNAPPY")
    genuine["dictionary"] = write(schema, groups, 1, use_dictionary=True)
    text = pa.schema([pa.field("envelope", pa.struct([pa.field("token", pa.string())]))])
    genuine["annotated"] = write(text, [[{"envelope": {"token": "a"}}]], 2)
    code, checked = [LEAN], {}
    for version in (1, 2):
        label = f"v{version}"
        checked[version] = inspect(genuine[label], schema, groups, version)
        for (group, column), (lo, hi, pages) in checked[version].items():
            path, rep, defn, stops = LAYOUT[column]
            path_term = lst(f"({ordinal}, {json.dumps(name)})" for ordinal, name in path)
            code.append(f'  check (← load folder "{label}") {column} {path_term} {rep} {defn} '
                        f'{lst(map(str, stops))} {group} ⟨{lo}, {hi}⟩ {lst(page_term(page, version) for page in pages)}')

    assert any(value == b"" for _, _, pages in checked[2].values() for page in pages for value in page[-1])
    assert any(value is None for _, _, pages in checked[2].values() for page in pages for value in page[-1])
    group, column = late = (1, 2)
    names = [name for _, name in LAYOUT[column][0]]
    address = tuple_term((group, column, json.dumps(names)))
    lo, hi, pages = checked[1][late]
    at, body_at, end, _, _, start, *_ = pages[-1]
    original = genuine["v1"]
    corrupted = bytearray(original)
    corrupted[end - 1] ^= 1
    crc = zlib.crc32(original[body_at:end])
    computed = zlib.crc32(corrupted[body_at:end])
    authored = {"late_crc_v1": bytes(corrupted)}

    original_v2 = genuine["v2"]
    chunks = NATIVE["raw_chunks"](original_v2)
    pages2 = checked[2][late][2]
    short_at = max(index for index, page in enumerate(pages2) if any(value for value in page[-1]))
    assert short_at > 0
    header, body = NATIVE["TWO"]["header_body"](chunks[late][short_at])
    short = V2["encode"](header, body[:-1], resize=True)
    changed = [*chunks[late][:short_at], short, *chunks[late][short_at + 1:]]
    authored["late_short_value_v2"] = NATIVE["repack"](original_v2, chunks | {late: changed})
    lo2, hi2 = next((start, stop) for key, _, start, stop in V2["columns"](authored["late_short_value_v2"]) if key == late)
    at2 = list(FRAMES(authored["late_short_value_v2"], lo2, hi2))[short_at][0]

    first_index, first_page = next((index, page) for index, page in enumerate(pages) if any(page[-1]))
    dict_meta = next(meta for key, meta, _, _ in V2["columns"](genuine["dictionary"]) if key == late)
    encodings = lst(map(str, THRIFT["list_field"](dict_meta, 2)))
    controls = [
        '  badSchema (← load folder "v1") 3 (.physical 3 .int32)',
        '  badSchema (← load folder "annotated") 0 (.annotation ⟨2, ["envelope", "token"]⟩)',
        f'  badBinding (← load folder "snappy") {column} {group} (.column {address} (.codec 1))',
        f'  badBinding (← load folder "dictionary") {column} {group} (.column {address} (.encodings {encodings}))',
        f'  badChunk (← load folder "v1") {column} {group} {{ chunk.maxSlots := 0 }} '
        f'(.chunk {address} ⟨{lo}, {hi}⟩ .slotLimit)',
        f'  badChunk (← load folder "v1") {column} {group} {{ values := ⟨0, 16777216⟩ }} '
        f'(.page {address} {first_index} {first_page[0]} {tuple_term(first_page[5])} (.plain .totalByteLimit))',
        f'  badChunk (← load folder "v1") {column} {group} {{ values := ⟨16777216, 0⟩ }} '
        f'(.page {address} {first_index} {first_page[0]} {tuple_term(first_page[5])} (.plain .valueByteLimit))',
        f'  badChunk (← load folder "late_crc_v1") {column} {group} {{}} '
        f'(.page {address} {len(pages)-1} {at} {tuple_term(start)} (.checksum (.mismatch {crc} {computed})))',
        f'  badChunk (← load folder "late_short_value_v2") {column} {group} {{}} '
        f'(.page {address} {short_at} {at2} {tuple_term(pages2[short_at][5])} (.plain .truncated))',
    ]
    for label, wire in (genuine | authored).items():
        (folder / f"{label}.parquet").write_bytes(wire)
    V2["run_lean"](folder, "RecursiveByteArray.lean", code + controls)
    counts = [sum(len(pages) for _, _, pages in checked[version].values()) for version in (1, 2)]
    print(f"Checked {counts[0]} original V1 and {counts[1]} original V2 BYTE_ARRAY pages, "
          f"three selected leaves in each of four groups, and {len(controls)} typed controls")
    return {"producer": TREE["COMPILER"]["BASE"]["producer"](),
            "genuine_parquet": NATIVE["fingerprints"](genuine),
            "authored_parquet": NATIVE["fingerprints"](authored)}


def main():
    with tempfile.TemporaryDirectory() as scratch:
        pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
