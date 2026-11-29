"""Check native mixed Parquet output against genuine PyArrow input and page bytes."""

from importlib.metadata import version
import json
from pathlib import Path
import platform
import runpy
import struct
import tempfile
import zlib

import pyarrow as pa
import pyarrow.parquet as pq


HERE = Path(__file__).resolve().parent
EVENTS = runpy.run_path(str(HERE.parent / "parquet-recursive-mixed-events-oracle/check.py"))
ROWS, MIXED, V2, NATIVE, lst = (EVENTS[key] for key in ("ROWS", "MIXED", "V2", "NATIVE", "lst"))
FRAMES, LEVEL, LAYOUT = (MIXED[key] for key in ("FRAMES", "LEVEL", "LAYOUT"))
THRIFT = EVENTS["FRAMING"]["THRIFT"]


LEAN = """
module

import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.Defs

open Silmaril.Formats Silmaril.Formats.Parquet
open RecursiveSchema.Tree.Mixed
open Arrow.RecursiveSchema (Schema LogicalKind)
open Arrow.RecursiveSchema.Batch.Rows (Observation)

set_option maxRecDepth 8192

private def take {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError (reprStr error))

private def declaration {limits : Snapshot.Limits} {bytes : Bytes} (source : Source limits bytes) :
    Schema LogicalKind :=
  ⟨Rows.Events.fields source.schema⟩

private def check (folder : System.FilePath) (label : String) (schema : Schema LogicalKind)
    (expected : List Observation) (insertZero checksum : Bool) : IO Unit := do
  let input : Bytes := ⟨← IO.FS.readBinFile (folder / (label ++ ".source.parquet"))⟩
  let source ← take (openFile {} input)
  let groups ← (List.range source.snapshot.groupCount).mapM fun ordinal => do
    let result ← take (Rows.readGroupChecked source.schema {} ordinal)
    pure result.observation
  unless declaration source == schema && groups == expected do
    throw (IO.userError "input schema or observed groups differ")
  let rows := if insertZero then groups.take 1 ++ [⟨0, []⟩] ++ groups.drop 1 else groups
  let output ← take (Writer.emit {} ⟨schema, rows, checksum⟩)
  let reopened ← take (openFile {} output.bytes)
  unless declaration reopened == schema && reopened.snapshot.groupCount == rows.length do
    throw (IO.userError "emitted schema or group count differs")
  for (batch, ordinal) in rows.zipIdx do
    let result ← take (Rows.readGroupChecked reopened.schema {} ordinal)
    unless result.observation == batch do throw (IO.userError "emitted group differs")
  IO.FS.writeBinFile (folder / (label ++ ".parquet")) output.bytes.data

private def refuse (limits : Writer.Limits) (input : Writer.Input) (wanted : Writer.Error) : IO Unit :=
  match Writer.emit limits input with
  | .error actual =>
    unless actual = wanted do throw (IO.userError s!"expected {repr wanted}, got {repr actual}")
  | .ok _ => throw (IO.userError "expected a typed writer refusal")

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def declaration(schema):
    return f"⟨{lst(EVENTS['declared_field'](field) for field in schema)}⟩"


def observations(schema, groups):
    return lst(ROWS["observation_term"](rows, schema) for rows in groups)


def cases():
    schema, accepted, expected, _, _ = EVENTS["fixtures"]()
    source_pins = json.loads((EVENTS["HERE"] / "fixtures.json").read_text(encoding="utf-8"))
    assert NATIVE["fingerprints"]({"schema_only": accepted["schema_only"]}) == source_pins["genuine_parquet"]
    nullable = schema.set(0, pa.field("flag", pa.bool_()))
    groups = [[dict(row, flag=None if i % 5 == 0 else row["flag"]) for i, row in enumerate(rows)]
              for rows in expected["v1"]]
    groups.append([dict(row, flag=None) for row in expected["v1"][0][:3]])
    extra = MIXED["BOOL"]["write"](nullable, groups, 2)
    return {
        "v1": (schema, expected["v1"], accepted["v1"], False, True),
        "v2": (schema, expected["v2"], accepted["v2"], False, True),
        "nullable": (nullable, groups, extra, True, False),
        "schema_only": (schema, [], accepted["schema_only"], False, True),
    }


def plain_bits(values):
    output = bytearray((len(values) + 7) // 8)
    for i, value in enumerate(values):
        assert type(value) is bool
        output[i // 8] |= int(value) << (i % 8)
    return bytes(output)


def projected_columns(schema):
    return [i for field in schema for i, entry in enumerate(LAYOUT) if entry[0][0] == field.name]


def leaf_ordinals(schema):
    ordinal = 1

    def visit(field):
        nonlocal ordinal
        here, ordinal = ordinal, ordinal + 1
        if pa.types.is_list(field.type):
            ordinal += 1
            yield from visit(field.type.value_field)
        elif pa.types.is_struct(field.type):
            for child in field.type:
                yield from visit(child)
        else:
            yield here

    return [leaf for field in schema for leaf in visit(field)]


def trace(rows, original_column, nullable):
    if original_column == 0 and nullable:
        return [(0, int(row["flag"] is not None), row["flag"]) for row in rows]
    return list(MIXED["trace"](rows, original_column))


def inspect(wire, schema, groups, checksum, *, crossing_min=4, require_empty_nullable=True):
    assert wire[:4] == wire[-4:] == b"PAR1"
    footer = NATIVE["metadata"](wire)
    original = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
    assert original.schema_arrow.equals(schema, check_metadata=True)
    assert original.num_row_groups == len(groups) and original.metadata.num_rows == sum(map(len, groups))
    assert [original.read_row_group(i).to_pylist() for i in range(len(groups))] == groups
    columns = projected_columns(schema)
    assert original.metadata.num_columns == len(columns)
    flag = schema.get_field_index("flag")
    nullable = flag >= 0 and schema[flag].nullable
    for column, (original_column, ordinal) in enumerate(zip(columns, leaf_ordinals(schema), strict=True)):
        path, _, maxrep, maxdef, _, kind, _ = LAYOUT[original_column]
        leaf = original.schema.column(column)
        raw = THRIFT["list_field"](footer, 2)[ordinal]
        tag = {"boolean": 0, "int32": 1, "int64": 2}[kind]
        assert raw[1][1] == tag
        assert (leaf.path, leaf.physical_type, leaf.max_repetition_level, leaf.max_definition_level) == (
            ".".join(path), kind.upper(), maxrep, maxdef + int(original_column == 0 and nullable))

    pages = crossings = empty_boolean = 0
    offset, group_start = 4, 4
    for (group, column), meta, lo, hi in V2["columns"](wire):
        original_column = columns[column]
        path, _, maxrep, maxdef, _, kind, _ = LAYOUT[original_column]
        assert meta[1][1] == {"boolean": 0, "int32": 1, "int64": 2}[kind]
        assert THRIFT["list_field"](meta, 2) == [0, 3]
        assert [piece.decode() for piece in THRIFT["list_field"](meta, 3)] == list(path)
        assert meta[4][1] == 0 and meta[9][1] == lo == offset
        assert meta[6][1] == meta[7][1] == hi - lo and all(key not in meta for key in (10, 11, 14, 15))
        physical_column = original.metadata.row_group(group).column(column)
        assert physical_column.compression == "UNCOMPRESSED"
        assert physical_column.dictionary_page_offset is None
        assert not physical_column.has_column_index and not physical_column.has_offset_index
        [(at, header, body_at, body)] = list(FRAMES(wire, lo, hi))
        assert at == lo and body_at + len(body) == hi
        assert header[1][1] == 0 and header[2][1] == header[3][1] == len(body)
        if checksum:
            assert header[4][1] & 0xffffffff == zlib.crc32(body)
        else:
            assert 4 not in header
        info = header[5][1]
        assert [info[i][1] for i in (2, 3, 4)] == [0, 3, 3]
        count = info[1][1]
        raw_rows = groups[group]
        maxdef += int(original_column == 0 and nullable)
        expected = trace(raw_rows, original_column, nullable)
        assert count == len(expected) == meta[5][1] == physical_column.num_values
        repetitions, after = LEVEL(body, maxrep, count) if maxrep else ([0] * count, body)
        definitions, payload = LEVEL(after, maxdef, count) if maxdef else ([0] * count, after)
        assert list(zip(repetitions, definitions, strict=True)) == [(r, d) for r, d, _ in expected]
        assert repetitions.count(0) == len(raw_rows)
        assert all((value is not None) == (df == maxdef) for _, df, value in expected)
        present = [value for _, _, value in expected if value is not None]
        if kind == "boolean":
            assert payload == plain_bits(present)
            crossings += len(present) > 8
            empty_boolean += bool(raw_rows) and not present
        else:
            code = "<i" if kind == "int32" else "<q"
            assert payload == b"".join(struct.pack(code, value) for value in present)
        offset = hi
        if column + 1 == len(columns):
            row_group = original.metadata.row_group(group)
            assert row_group.num_rows == len(raw_rows) and row_group.total_byte_size == offset - group_start
            group_start = offset
        pages += 1
    assert offset == len(wire) - 8 - int.from_bytes(wire[-8:-4], "little")
    assert pages == len(groups) * len(columns)
    if groups:
        assert crossings >= crossing_min
    if nullable and require_empty_nullable:
        assert empty_boolean > 0
    return pages, crossings


def verify(folder):
    leaf_pins = json.loads((ROWS["LEAF_DIR"] / "fixtures.json").read_text(encoding="utf-8"))
    producer = leaf_pins["producer"]
    assert platform.python_implementation() == "CPython" and platform.python_version() == producer["cpython"]
    assert pa.__version__ == producer["pyarrow"] and version("thrift") == producer["thrift"]
    sources = cases()
    lines = [LEAN]
    for label, (schema, groups, wire, insert, checksum) in sources.items():
        (folder / f"{label}.source.parquet").write_bytes(wire)
        source = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
        assert source.schema_arrow.equals(schema, check_metadata=True)
        assert [source.read_row_group(i).to_pylist() for i in range(source.num_row_groups)] == groups
        lines.append(f'  check folder "{label}" {declaration(schema)} {observations(schema, groups)} '
                     f'{str(insert).lower()} {str(checksum).lower()}')

    schema, groups, *_ = sources["v1"]
    first_slots = sum(len(list(MIXED["trace"](groups[0], col))) for col in range(len(LAYOUT)))
    all_slots = sum(len(list(MIXED["trace"](rows, col))) for rows in groups for col in range(len(LAYOUT)))
    lines.extend([
        f"  let mixed : Writer.Input := ⟨{declaration(schema)}, {observations(schema, groups)}, true⟩",
        '  let flag : Schema LogicalKind := ⟨[.node (some "flag") false .boolean []]⟩',
        '  let good : Writer.Input := ⟨flag, [⟨9, List.replicate 9 [some (.boolean false)]⟩], false⟩',
        '  let _ ← take (Writer.emit { chunk.maxBodyBytes := 2 } good)',
        '  refuse { chunk.maxBodyBytes := 1 } good (.page 0 0 (.bodyLimit 0))',
        '  refuse { chunk.framing.maxPages := 0 } good (.page 0 0 (.pageLimit 0))',
        '  refuse { maxGroups := 1 } mixed (.groupLimit 2)',
        '  refuse { maxTotalRows := 33 } mixed (.totalRowLimit 34)',
        '  refuse { maxColumns := 5 } mixed (.columnLimit 6)',
        f'  refuse {{ maxGroupSlots := 1 }} mixed (.groupSlotLimit 0 {first_slots})',
        f'  refuse {{ maxTotalSlots := {first_slots} }} mixed (.totalSlotLimit 1 {all_slots})',
        '  refuse {} ⟨flag, [⟨1, []⟩], false⟩ (.rowCount 0 1 0)',
        '  refuse {} ⟨flag, [⟨1, [[none]]⟩], false⟩ (.projection 0)',
        '  refuse {} ⟨flag, [⟨1, [[some (.int32 1)]]⟩], false⟩ (.projection 0)',
        '  refuse {} ⟨⟨[.node (some "flag") true .boolean flag.fields]⟩, [], false⟩ '
        '(.schema (.booleanArity ["flag"] 1))',
        '  refuse {} ⟨⟨flag.fields ++ flag.fields⟩, [], false⟩ (.schema (.duplicate ["flag"]))',
        '  refuse {} ⟨⟨[]⟩, [], false⟩ (.schema .emptyRoot)',
    ])
    V2["run_lean"](folder, "MixedTreeWriter.lean", lines)

    emitted = {}
    pages = crossings = groups_out = 0
    for label, (schema, groups, _, insert, checksum) in sources.items():
        wire = (folder / f"{label}.parquet").read_bytes()
        wanted = groups[:1] + [[]] + groups[1:] if insert else groups
        page_count, crossed = inspect(wire, schema, wanted, checksum)
        pages += page_count
        crossings += crossed
        groups_out += len(wanted)
        emitted[label] = wire
    assert emitted["v1"] == emitted["v2"]
    print(f"Checked four Lean files, {groups_out} physical groups, {pages} V1 pages, "
          f"{crossings} multibyte Boolean suffixes and 13 typed refusals")
    return {"nullable_pyarrow": NATIVE["fingerprints"]({"nullable": sources["nullable"][2]}),
            "emitted_parquet": NATIVE["fingerprints"](emitted)}


def main():
    pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as scratch:
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
