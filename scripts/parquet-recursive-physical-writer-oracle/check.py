"""Verify native Physical Tree output against pinned PyArrow and PLAIN V1 wire."""

import argparse
import json
from pathlib import Path
import runpy
import struct
import tempfile
import zlib

import pyarrow as pa
import pyarrow.parquet as pq


HERE = Path(__file__).resolve().parent
EVENTS_DIR = HERE.parent / "parquet-recursive-physical-events-oracle"
IPC_DIR = HERE.parent / "arrow-recursive-binary-stream-oracle"
EVENTS = runpy.run_path(str(EVENTS_DIR / "check.py"))
IPC = runpy.run_path(str(IPC_DIR / "check.py"))
MIXED = runpy.run_path(str(HERE.parent / "parquet-recursive-mixed-writer-oracle/check.py"))
PROFILE, BINARY, V2, NATIVE, lst = (EVENTS[key] for key in ("PROFILE", "BINARY", "V2", "NATIVE", "lst"))
THRIFT = PROFILE["THRIFT"]
FRAMES = PROFILE["FRAMES"]
ROWS = EVENTS["ROWS"]

LEAN = """
module

import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Defs

open Silmaril.Formats Silmaril.Formats.Parquet
open RecursiveSchema.Tree.Physical
open Arrow.RecursiveSchema.Stream.Events (declarations fieldName)

set_option maxRecDepth 8192

private def take {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError (reprStr cause))

private def write (folder : System.FilePath) (label : String) (limits : Writer.Limits)
    (input : Writer.Input) : IO Unit := do
  let output ← take (Writer.emit limits input)
  let ⟨schema, trace⟩ ← take (Rows.Events.read limits.tree.schema.snapshot limits.reader output.bytes)
  unless declarations schema == input.schema.fields.map (fun field => (fieldName field, field)) do
    throw (IO.userError s!"wrong reopened declaration for {label}")
  unless trace.batches.map (·.rowCount) == input.groups.map (·.rowCount) && decide (trace.termination = .eos) do
    throw (IO.userError s!"wrong reopened group counts or terminal event for {label}")
  IO.FS.writeBinFile (folder / (label ++ ".parquet")) output.bytes.data

private def refuse (limits : Writer.Limits) (input : Writer.Input) (wanted : Writer.Error) : IO Unit := do
  let .error actual := Writer.emit limits input | throw (IO.userError "expected typed writer refusal")
  unless actual = wanted do throw (IO.userError s!"expected {repr wanted}, got {repr actual}")

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def input_term(schema, groups, checksum):
    declaration = lst(map(EVENTS["field_term"], schema))
    batches = lst(ROWS["observation"](rows, schema) for rows in groups)
    return f"⟨⟨{declaration}⟩, {batches}, {str(checksum).lower()}⟩"


def expected_slots(rows, column):
    if column < 3:
        return list(BINARY["expected_trace"](rows, column))
    if column < 6:
        return list(PROFILE["trace"](rows, column))
    assert column == 6
    return [(0, 0, row["tag"]) for row in rows]


def schema_names(field, name):
    yield name
    if pa.types.is_list(field.type):
        yield "list"
        yield from schema_names(field.type.value_field, "element")
    elif pa.types.is_struct(field.type):
        for child in field.type:
            yield from schema_names(child, child.name)


def canonical_list_field(field):
    if pa.types.is_list(field.type):
        element = canonical_list_field(field.type.value_field).with_name("element")
        return field.with_type(pa.list_(element))
    if pa.types.is_struct(field.type):
        return field.with_type(pa.struct([canonical_list_field(child) for child in field.type]))
    return field


def inspect(wire, schema, groups, checksum, slots=None):
    source = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
    assert source.schema_arrow.equals(schema, check_metadata=True)
    assert source.num_row_groups == len(groups)
    assert source.metadata.num_rows == sum(map(len, groups))
    assert [source.read_row_group(i).to_pylist() for i in range(source.num_row_groups)] == groups

    tags = {"BOOLEAN": 0, "INT32": 1, "INT64": 2, "BYTE_ARRAY": 6}
    schema_elements = THRIFT["list_field"](NATIVE["metadata"](wire), 2)
    names = ["schema", *(name for field in schema for name in schema_names(field, field.name))]
    assert [element[4][1].decode() for element in schema_elements] == names
    for column, ordinal in enumerate(MIXED["leaf_ordinals"](schema)):
        raw = schema_elements[ordinal]
        kind = source.schema.column(column).physical_type
        assert raw[1][1] == tags[kind]
        if kind == "BYTE_ARRAY":
            assert 6 not in raw and 10 not in raw

    cursor, group_start = 4, 4
    pages = binary_values = 0
    for (group, column), meta, lo, hi in V2["columns"](wire):
        leaf = source.schema.column(column)
        kind = leaf.physical_type
        assert meta[1][1] == tags[kind]
        assert THRIFT["list_field"](meta, 2) == [0, 3]
        assert ".".join(piece.decode() for piece in THRIFT["list_field"](meta, 3)) == leaf.path
        assert meta[4][1] == 0 and meta[9][1] == lo == cursor
        assert meta[6][1] == meta[7][1] == hi - lo and all(key not in meta for key in (10, 11, 14, 15))
        chunk = source.metadata.row_group(group).column(column)
        assert chunk.dictionary_page_offset is None and not chunk.has_column_index and not chunk.has_offset_index
        [(offset, header, start, body)] = list(FRAMES(wire, lo, hi))
        assert offset == lo and start + len(body) == hi
        assert header[1][1] == 0 and header[2][1] == header[3][1] == len(body)
        if checksum:
            assert header[4][1] & 0xFFFFFFFF == zlib.crc32(body)
        else:
            assert 4 not in header
        info = header[5][1]
        assert [info[key][1] for key in (2, 3, 4)] == [0, 3, 3]
        count = info[1][1]
        assert count == meta[5][1] == chunk.num_values
        maxrep, maxdef = leaf.max_repetition_level, leaf.max_definition_level
        level = MIXED["LEVEL"]
        reps, remaining = level(body, maxrep, count) if maxrep else ([0] * count, body)
        defs, payload = level(remaining, maxdef, count) if maxdef else ([0] * count, remaining)
        assert reps.count(0) == len(groups[group])
        present = defs.count(maxdef)
        if kind == "BYTE_ARRAY":
            values = BINARY["inspect_values"](payload, defs, maxdef)
            encoded = b"".join(struct.pack("<i", len(value)) + value for value in values if value is not None)
            assert payload == encoded
            binary_values += present
        else:
            if kind == "BOOLEAN":
                decoded = [bool(payload[i // 8] & (1 << (i % 8))) for i in range(present)]
                assert payload == MIXED["plain_bits"](decoded)
            else:
                code = "i" if kind == "INT32" else "q"
                decoded = struct.unpack(f"<{present}{code}", payload)
            data = iter(decoded)
            values = [next(data) if level == maxdef else None for level in defs]
        if slots is not None:
            assert list(zip(reps, defs, values, strict=True)) == slots(groups[group], column)
        cursor = hi
        if column + 1 == source.metadata.num_columns:
            row_group = source.metadata.row_group(group)
            assert row_group.num_rows == len(groups[group])
            assert row_group.total_byte_size == hi - group_start
            group_start = hi
        pages += 1
    assert cursor == len(wire) - 8 - int.from_bytes(wire[-8:-4], "little")
    assert pages == len(groups) * source.metadata.num_columns
    return pages, binary_values


def verify(folder):
    source_pins = json.loads((EVENTS_DIR / "fixtures.json").read_text(encoding="utf-8"))
    assert EVENTS["verify"](folder) == source_pins
    code, expected = [LEAN], {}
    for label in ("v1", "v2", "physical_zero_group", "schema_only"):
        source = pq.ParquetFile(folder / f"{label}.parquet", page_checksum_verification=True)
        schema = source.schema_arrow
        groups = [source.read_row_group(i).to_pylist() for i in range(source.num_row_groups)]
        checksum = label != "physical_zero_group"
        code.append(f'  write folder "from_{label}" {{}} {input_term(schema, groups, checksum)}')
        expected[f"from_{label}"] = schema, groups, checksum, expected_slots

    ipc = IPC["produce"]()["nested"]
    ipc_pins = json.loads((IPC_DIR / "fixtures.json").read_text(encoding="utf-8"))
    assert IPC["SCHEMA"]["fingerprint"](ipc) == ipc_pins["genuine_ipc"]["nested"]
    hidden = (b"hidden struct", b"hidden packet", b"hidden required", b"hidden in null list", b"hidden list")
    assert all(value in ipc for value in hidden)
    with pa.ipc.open_stream(ipc) as reader:
        schema = reader.schema
        groups = [batch.to_pylist() for batch in reader]
    assert list(map(len, groups)) == [6, 0, 4]
    code.append(f'  refuse {{}} {input_term(schema, [], False)} '
                '(.schema (.listElementName ["packet", "entries", "list", "élément"]))')
    schema = pa.schema([canonical_list_field(field) for field in schema], metadata=schema.metadata)
    code.append(f'  write folder "visible" {{}} {input_term(schema, groups, True)}')
    expected["visible"] = schema, groups, True, None

    schema = pa.schema([pa.field("value", pa.binary())])
    groups = [[{"value": b""}, {"value": None}, {"value": b"\x00\xff"}]]
    code.append(f"  let small : Writer.Input := {input_term(schema, groups, False)}")
    code.extend([
        '  write folder "exact_caps" { values := ⟨10, 2⟩ } small',
        '  refuse { values := ⟨10, 1⟩ } small (.page 0 0 (.plainValues 0 .valueByteLimit))',
        '  refuse { values := ⟨9, 2⟩ } small (.page 0 0 (.plainValues 0 .totalByteLimit))',
        '  refuse { tree.chunk.maxBodyBytes := 0 } small (.page 0 0 (.bodyLimit 0))',
        '  refuse { tree.maxGroups := 0 } small (.groupLimit 1)',
        '  refuse {} { small with schema := ⟨[]⟩ } (.schema .emptyRoot)',
        '  refuse {} { small with schema := ⟨[.node none true .binary []]⟩ } (.schema (.missingName []))',
        '  let name := some "value"',
        '  let field : Arrow.RecursiveSchema.Field Arrow.RecursiveSchema.Binary.Kind := .node name true .binary []',
        '  refuse {} { small with schema := ⟨[field, field]⟩ } (.schema (.duplicate ["value"]))',
        '  refuse {} { small with schema := ⟨[.node name true .binary [field]]⟩ } (.schema (.byteArrayArity ["value"] 1))',
        '  refuse {} { small with schema := ⟨[.node name false .binary []]⟩ } (.projection 0)',
        '  refuse {} { small with groups := [⟨1, [[some (.leaf (.mixed (.boolean false)))]]⟩] } (.projection 0)',
    ])
    expected["exact_caps"] = schema, groups, False, None
    EVENTS["V2"]["run_lean"](folder, "PhysicalTreeWriter.lean", code)

    emitted, pages, values = {}, 0, 0
    for label, case in expected.items():
        wire = (folder / f"{label}.parquet").read_bytes()
        count, present = inspect(wire, *case)
        pages += count
        values += present
        emitted[label] = wire
    assert all(value not in emitted["visible"] for value in hidden)
    assert emitted["from_v1"] == emitted["from_v2"]
    print(f"Checked {len(emitted)} native files, {pages} original V1 pages, {values} present BYTE_ARRAY values, "
          "hidden octets, explicit zero-row groups and eleven typed refusals")
    return {
        "parquet_source_pins": "../parquet-recursive-physical-events-oracle/fixtures.json",
        "ipc_source_pins": "../arrow-recursive-binary-stream-oracle/fixtures.json",
        "output_parquet": NATIVE["fingerprints"](emitted),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    args = parser.parse_args()
    pins = HERE / "fixtures.json"
    with tempfile.TemporaryDirectory() as path:
        actual = verify(Path(path))
    if args.regenerate:
        pins.write_text(json.dumps(actual, indent=2) + "\n", encoding="utf-8")
    else:
        assert actual == json.loads(pins.read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
