"""Check typed Physical Tree rows against original PyArrow carriers and leaf slots."""

import json
from pathlib import Path
import runpy
import tempfile

import pyarrow as pa
import pyarrow.parquet as pq


HERE = Path(__file__).resolve().parent
PROFILE_DIR = HERE.parent / "parquet-recursive-physical-tree-oracle"
PROFILE = runpy.run_path(str(PROFILE_DIR / "check.py"))
MIXED_ROWS = runpy.run_path(str(HERE.parent / "parquet-recursive-mixed-rows-oracle/check.py"))
EVENTS = runpy.run_path(str(HERE.parent / "parquet-recursive-mixed-events-oracle/check.py"))
BINARY, NATIVE, FRAMES, V2, LAYOUT, lst = (
    PROFILE[key] for key in ("BINARY", "NATIVE", "FRAMES", "V2", "LAYOUT", "lst")
)


LEAN = """
module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Defs

open Silmaril.Formats Silmaril.Formats.Parquet
open RecursiveSchema.Tree.Physical
open RecursiveSchema.Tree.Physical.Rows
open RecursiveSchema.ListPath.Rows (Atom)

set_option maxRecDepth 8192

local instance : BEq Payload := ⟨fun left right => decide (left = right)⟩
deriving instance BEq for Value

private def load (folder : System.FilePath) (label : String) : IO Bytes :=
  return ⟨← IO.FS.readBinFile (folder / (label ++ ".parquet"))⟩

private def take {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError (reprStr cause))

private def check (wire : Bytes) (group groupCount : Nat) (wanted : Observation)
    (trace : List (List (Atom Payload))) : IO Unit := do
  let source ← take (openFile {} wire)
  unless source.snapshot.groupCount = groupCount do throw (IO.userError "wrong original group count")
  let result ← take (readGroupChecked source.schema {} group)
  let direct ← take (readGroup source.schema {} group)
  unless decide (result.observation.rowCount = wanted.rowCount ∧ direct.rowCount = wanted.rowCount) &&
      result.observation.rows == wanted.rows && direct.rows == wanted.rows do
    throw (IO.userError s!"wrong logical values or row count in group {group}")
  unless result.input.leaves.map CheckedLeaf.column == List.range source.schema.leaves.size do
    throw (IO.userError "wrong original physical order")
  let original := result.input.leaves.map (fun leaf => originalAtoms leaf.bound.carrier leaf.observation)
  let projected := RecursiveSchema.Tree.Rows.Projection.traceFor cells (schemaWidths source.schema)
    result.input.leaves.length 32 source.schema.schema.fields result.observation.rows
  unless decide (original = trace ∧ projected = some trace.toArray) do
    throw (IO.userError s!"wrong original or reprojected slots in group {group}")

private def schemaOnly (wire : Bytes) : IO Unit := do
  let source ← take (openFile {} wire)
  unless source.snapshot.groupCount = 0 ∧ source.schema.leaves.size = 6 do
    throw (IO.userError "wrong schema-only source")
  let .error (.leaf 0 (.group (.group 0))) := readGroupChecked source.schema {} 0 |
    throw (IO.userError "wrong schema-only group refusal")

private def refusal (wire : Bytes) (group : Nat) (expected : Rows.Error) (checkedLeaves : Bool)
    (caps : Limits := {}) : IO Unit := do
  let source ← take (openFile {} wire)
  if checkedLeaves then
    let leaves ← take (readGroupLeaves source.schema caps group)
    unless leaves.leaves.length = 6 do throw (IO.userError "incomplete original leaf reads")
  let .error seen := readGroupChecked source.schema caps group |
    throw (IO.userError "expected typed row-group refusal")
  unless seen = expected do throw (IO.userError s!"expected {repr expected}, got {repr seen}")

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def payload(value, field_type):
    if pa.types.is_binary(field_type):
        return f".byteArray (Bytes.ofList {lst(map(str, value))})"
    if pa.types.is_boolean(field_type):
        return f".mixed (.boolean {str(value).lower()})"
    if pa.types.is_int32(field_type):
        return f".mixed (.signed (.int32 ({value})))"
    assert pa.types.is_int64(field_type)
    return f".mixed (.signed (.int64 ({value})))"


def cell(value, field_type):
    if value is None:
        return "none"
    if pa.types.is_struct(field_type):
        return "some (.struct " + lst(cell(value[field.name], field.type) for field in field_type) + ")"
    if pa.types.is_list(field_type):
        return "some (.list " + lst(cell(item, field_type.value_type) for item in value) + ")"
    return f"some (.leaf ({payload(value, field_type)}))"


def observation(rows, schema):
    return f"⟨{len(rows)}, {lst(lst(cell(row[field.name], field.type) for field in schema) for row in rows)}⟩"


def group_trace(pages, group):
    fields = (pa.binary(), pa.binary(), pa.binary(), pa.int32(), pa.bool_(), pa.int64())

    def one_column(column, field_type):
        for page in pages[group, column][2]:
            for rep, definition, value in zip(*page[-3:], strict=True):
                word = "none" if value is None else f"some ({payload(value, field_type)})"
                yield f"⟨{rep}, {definition}, {word}⟩"

    return lst(lst(one_column(column, field_type)) for column, field_type in enumerate(fields))


def checked_carrier(wire, schema, groups, version):
    inspected = BINARY["inspect"](wire, schema, groups, version)
    for (group, column), metadata, lo, hi in V2["columns"](wire):
        if column >= 3:
            inspected[group, column] = PROFILE["inspect_neighbor"](wire, lo, hi, metadata, groups[group], column, version)
    return inspected


def original_frames(wire, group, column):
    lo, hi = next((start, stop) for key, _, start, stop in V2["columns"](wire) if key == (group, column))
    return list(FRAMES(wire, lo, hi))


def topology_control(wire, rows, inspected):
    group, row, binary, sibling = 1, 1, 2, 1
    assert rows[row]["envelope"]["items"] == []
    slot = len(list(BINARY["expected_trace"](rows[:row], binary)))
    assert slot == len(list(BINARY["expected_trace"](rows[:row], sibling)))
    chunks = NATIVE["raw_chunks"](wire)
    page_ordinal = None
    for ordinal, page in enumerate(inspected[group, binary][2]):
        _, _, _, rep_bytes, def_end, start, stop, _, definitions, _ = page
        if start[0] <= slot < stop[0]:
            local = slot - start[0]
            assert definitions[local] == 2
            edited = [*definitions[:local], 1, *definitions[local + 1:]]
            header, body = NATIVE["TWO"]["header_body"](chunks[group, binary][ordinal])
            body = body[:rep_bytes] + MIXED_ROWS["definition_section"](edited) + body[def_end:]
            chunks[group, binary][ordinal] = V2["encode"](header, body, resize=True)
            page_ordinal = ordinal
            break
    assert page_ordinal is not None
    reframed = NATIVE["repack"](wire, chunks)

    def point(column):
        path = json.dumps([name for _, name in LAYOUT[column][0]])
        ordinal = next(i for i, page in enumerate(inspected[group, column][2]) if page[5][0] <= slot < page[6][0])
        offset = original_frames(reframed, group, column)[ordinal][0]
        return f'(.slot ⟨⟨{group}, {column}, {path}⟩, {ordinal}, {offset}, {slot}⟩)'

    error = (f'(.join {group} (.presence ⟨{row}, []⟩ ⟨3, ["envelope", "items"]⟩ '
             f'{point(sibling)} {point(binary)} .empty .null))')
    return reframed, error


def verify(folder):
    schema, expected = PROFILE["inputs"]()
    pins = json.loads((PROFILE_DIR / "fixtures.json").read_text(encoding="utf-8"))
    write = BINARY["write"]
    genuine = {f"v{v}": write(schema, expected, v, column_encoding="PLAIN") for v in (1, 2)}
    assert NATIVE["fingerprints"](genuine) == {key: pins["genuine_parquet"][key] for key in genuine}
    genuine["schema_only"] = write(schema, [], 2, column_encoding="PLAIN")

    checked = {v: checked_carrier(genuine[f"v{v}"], schema, expected, v) for v in (1, 2)}
    topology, join_error = topology_control(genuine["v1"], expected[1], checked[1])
    crc, crc_error = PROFILE["crc_control"](genuine["v2"], checked[2], 2, 2)
    combined, combined_error = PROFILE["crc_control"](topology, checked[1], 2, 1)
    zero = EVENTS["physical_zero_group"](genuine["v2"])
    authored = {"shared_presence": topology, "late_binary_crc": crc, "crc_before_join": combined,
                "physical_zero_group": zero}

    code = [LEAN]
    for version in (1, 2):
        label = f"v{version}"
        opened = pq.ParquetFile(pa.BufferReader(genuine[label]), page_checksum_verification=True)
        assert opened.schema_arrow.equals(schema, check_metadata=True)
        for group in range(opened.num_row_groups):
            rows = opened.read_row_group(group).to_pylist()
            assert rows == expected[group]
            code.append(f'  check (← load folder "{label}") {group} {opened.num_row_groups} '
                        f'{observation(rows, schema)} {group_trace(checked[version], group)}')

    opened = pq.ParquetFile(pa.BufferReader(zero), page_checksum_verification=True)
    assert opened.schema_arrow.equals(schema, check_metadata=True) and opened.num_row_groups == 3
    assert [opened.read_row_group(i).to_pylist() for i in range(3)] == [expected[0], [], expected[1]]
    for group, old_group in ((0, 0), (2, 1)):
        code.append(f'  check (← load folder "physical_zero_group") {group} 3 '
                    f'{observation(expected[old_group], schema)} {group_trace(checked[2], old_group)}')
    code.append('  check (← load folder "physical_zero_group") 1 3 ⟨0, []⟩ [[], [], [], [], [], []]')
    opened = pq.ParquetFile(pa.BufferReader(genuine["schema_only"]))
    assert opened.schema_arrow.equals(schema, check_metadata=True) and opened.num_row_groups == 0
    code.append('  schemaOnly (← load folder "schema_only")')

    for label, error, leaf_success, version in (
        ("shared_presence", join_error, True, 1),
        ("late_binary_crc", f"(.leaf 1 {crc_error})", False, 2),
        ("crc_before_join", f"(.leaf 1 {combined_error})", False, 1),
    ):
        code.append(f'  check (← load folder "{label}") 0 2 '
                    f'{observation(expected[0], schema)} {group_trace(checked[version], 0)}')
        code.append(f'  refusal (← load folder "{label}") 1 {error} {str(leaf_success).lower()}')
    code.append('  refusal (← load folder "v1") 1 (.leaf 1 (.group (.columnLimit 1 6))) false '
                '{ rows.maxColumns := 5 }')

    for label, wire in (genuine | authored).items():
        (folder / f"{label}.parquet").write_bytes(wire)
    V2["run_lean"](folder, "RecursivePhysicalRows.lean", code)
    pages = [sum(len(chunk[2]) for chunk in checked[v].values()) for v in (1, 2)]
    print(f"Checked {pages[0]} V1 and {pages[1]} V2 original pages, {sum(map(len, expected))} typed rows per version, "
          "an explicit zero-row group, schema-only and four typed controls")
    return {"producer": pins["producer"], "genuine_parquet": NATIVE["fingerprints"](genuine),
            "authored_parquet": NATIVE["fingerprints"](authored)}


def main():
    with tempfile.TemporaryDirectory() as scratch:
        pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
