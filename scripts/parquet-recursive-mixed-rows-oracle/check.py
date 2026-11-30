"""Compare checked mixed rows, typed reprojection, and reached original errors."""

import itertools
import json
from pathlib import Path
import runpy
import struct
import tempfile
import zlib

import pyarrow as pa
import pyarrow.parquet as pq


HERE = Path(__file__).resolve().parent
LEAF_DIR = HERE.parent / "parquet-recursive-mixed-tree-oracle"
MIXED = runpy.run_path(str(LEAF_DIR / "check.py"))
V2, NATIVE, FRAMES, LEVEL, LAYOUT, lst = (
    MIXED[key] for key in ("V2", "NATIVE", "FRAMES", "LEVEL", "LAYOUT", "lst")
)
FRAMING = runpy.run_path(str(HERE.parent / "parquet-recursive-dictionary-v1-oracle/check.py"))

LEAN = MIXED["LEAN"].split("public def main", 1)[0].replace(
    "Tree.Mixed.Defs", "Tree.Mixed.Rows.Defs"
) + """
open RecursiveSchema.Tree.Occurrences (Addressed)

private def typedPayload : Value → Rows.Payload
  | .bit flag => .boolean flag
  | .int32 value => .signed (.int32 value)
  | .int64 value => .signed (.int64 value)

private def addressed (group column : Nat) (leaf : ExpectedLeaf) : List (Addressed Rows.Payload) := Id.run do
  let mut first := 0
  let mut expected := []
  for (page, ordinal) in leaf.pages.zipIdx do
    let entries := (page.repetitions.zip (page.definitions.zip page.values)).zipIdx first
    expected := expected ++ entries.map (fun ((rep, defn, value), slot) =>
      ⟨⟨⟨group, column, leaf.path⟩, ordinal, page.header, slot⟩, ⟨rep, defn, value.map typedPayload⟩⟩)
    first := first + entries.length
  return expected

private def checkRows (wire : Bytes) (group : Nat) (expected : Rows.Observation)
    (leaves : List ExpectedLeaf) : IO Unit := do
  let source ← take (openFile {} wire)
  let result ← take (Rows.readGroupChecked source.schema {} group)
  unless result.observation == expected do
    throw (IO.userError s!"group {group} differs from PyArrow rows")
  let wanted := (leaves.zipIdx.map fun (leaf, column) => addressed group column leaf).toArray
  let original := Rows.tapes result.input
  unless original.map (·.slots.toList) = wanted do
    throw (IO.userError s!"group {group} differs from the independent addressed wire inspection")
  let projected := RecursiveSchema.Tree.Rows.Projection.traceFor Rows.cells (Rows.schemaWidths source.schema)
    leaves.length ({} : Snapshot.Limits).maxSchemaDepth source.schema.schema.fields result.observation.rows
  unless projected = some (wanted.map fun slots => slots.map (·.atom)) do
    throw (IO.userError s!"group {group} lost original typed slots in reprojection")

private def refuseRows (wire : Bytes) (group : Nat) (expected : Rows.Error)
    (allLeavesValid : Bool) : IO Unit := do
  let source ← take (openFile {} wire)
  if allLeavesValid then
    let _ ← take (readGroupLeaves source.schema {} group)
  let .error actual := Rows.readGroupChecked source.schema {} group |
    throw (IO.userError "expected row-group refusal")
  unless actual = expected do throw (IO.userError s!"expected {repr expected}, got {repr actual}")

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def cell_term(value, dtype):
    if value is None:
        return "none"
    if pa.types.is_boolean(dtype):
        return f"some (.boolean {str(value).lower()})"
    if pa.types.is_int32(dtype) or pa.types.is_int64(dtype):
        return f"some (.{dtype} ({value}))"
    if pa.types.is_struct(dtype):
        return f"some (.struct {row_term(value, dtype)})"
    assert pa.types.is_list(dtype)
    return f"some (.list {lst(cell_term(item, dtype.value_type) for item in value)})"


def row_term(row, fields):
    return lst(cell_term(row[field.name], field.type) for field in fields)


def observation_term(rows, schema):
    return f"⟨{len(rows)}, {lst(row_term(row, schema) for row in rows)}⟩"


def uleb(value):
    output = bytearray()
    while value >= 128:
        output.append((value & 127) | 128)
        value >>= 7
    return bytes(output) + bytes([value])


def definition_section(definitions):
    body = bytearray()
    for level, run in itertools.groupby(definitions):
        body.extend(uleb(2 * sum(1 for _ in run)))
        body.append(level)
    return struct.pack("<I", len(body)) + body


def frames_for(wire, group, column):
    lo, hi = next((lo, hi) for key, _, lo, hi in V2["columns"](wire) if key == (group, column))
    return list(FRAMES(wire, lo, hi))


def point(wire, group, column, slot):
    first = 0
    for ordinal, (start, header, _, _) in enumerate(frames_for(wire, group, column)):
        count = header[5][1][1][1]
        if slot < first + count:
            return f'(.slot ⟨⟨{group}, {column}, {json.dumps(LAYOUT[column][0])}⟩, {ordinal}, {start}, {slot}⟩)'
        first += count
    raise AssertionError("missing original slot")


def topology_control(wire, rows):
    group, row, boolean, signed = 1, 5, 2, 3
    assert rows[row]["items"] is None
    slots = [sum(1 for _ in MIXED["trace"](rows[:row], column)) for column in (boolean, signed)]
    original = list(MIXED["trace"](rows, boolean))
    changed = original.copy()
    assert changed[slots[0]] == (0, 0, None)
    changed[slots[0]] = (0, 1, None)

    chunks = FRAMING["raw_chunks"](wire)
    first = 0
    for ordinal, (_, header, _, body) in enumerate(frames_for(wire, group, boolean)):
        count = header[5][1][1][1]
        if first <= slots[0] < first + count:
            _, rep_tail = LEVEL(body, 1, count)
            _, packed = LEVEL(rep_tail, 3, count)
            edited = changed[first:first + count]
            new_body = body[:len(body) - len(rep_tail)] + definition_section([df for _, df, _ in edited]) + packed
            chunks[group, boolean][ordinal] = FRAMING["encode"](header, new_body)
        first += count
    assert first == len(original)
    reframed = FRAMING["repack"](wire, chunks)
    first = 0
    for frame in frames_for(reframed, group, boolean):
        count, _ = MIXED["inspect_page"](frame, 1, 1, 3, "boolean", changed[first:])
        first += count
    assert first == len(changed)
    left, right = (point(reframed, group, column, slot) for column, slot in zip((boolean, signed), slots, strict=True))
    refusal = f'(.join (.presence ⟨{row}, []⟩ ⟨3, ["items"]⟩ {left} {right} .empty .null))'
    return reframed, refusal


def crc_control(wire):
    group, column = 1, 4
    start, _, payload, original = frames_for(wire, group, column)[0]
    changed = bytearray(wire)
    changed[payload] ^= 1
    expected = zlib.crc32(original)
    actual = zlib.crc32(changed[payload:payload + len(original)])
    path = json.dumps(LAYOUT[column][0])
    refusal = (f'(.leaf (.boolean {column} (.page ⟨{group}, {column}, {path}⟩ 0 {start} ⟨0, 0, 0⟩ '
               f'(.v2 (.checksum (.mismatch {expected} {actual}))))))')
    return bytes(changed), refusal


def verify(folder):
    pins = json.loads((LEAF_DIR / "fixtures.json").read_text(encoding="utf-8"))
    schema, groups = MIXED["schema_and_rows"]()
    write = MIXED["BOOL"]["write"]
    genuine = {f"v{version}": write(schema, groups, version) for version in (1, 2)}
    assert NATIVE["fingerprints"](genuine) == {name: pins["genuine_parquet"][name] for name in genuine}

    checks, pages = [LEAN], 0
    accepted = {}
    for version in (1, 2):
        name = f"v{version}"
        wire = genuine[name]
        inspected, count, _ = MIXED["inspect"](wire, schema, groups, version)
        pages += count
        parquet = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
        for group in range(parquet.num_row_groups):
            observed = parquet.read_row_group(group).to_pylist()
            args = f'{group} {observation_term(observed, schema)} {lst(inspected[group])}'
            checks.append(f'  checkRows (← load folder "{name}") {args}')
            accepted[name, group] = args

    topology, mismatch = topology_control(genuine["v1"], groups[1])
    crc, failure = crc_control(genuine["v2"])
    assert NATIVE["fingerprints"]({"late_boolean_crc": crc}) == pins["authored_parquet"]
    authored = {"late_shared_presence": topology}
    for name, baseline, refusal in (("late_shared_presence", "v1", mismatch), ("late_boolean_crc", "v2", failure)):
        checks.append(f'  checkRows (← load folder "{name}") {accepted[baseline, 0]}')
        checks.append(f'  refuseRows (← load folder "{name}") 1 {refusal} {str(name in authored).lower()}')
    for label, wire in (genuine | authored | {"late_boolean_crc": crc}).items():
        (folder / f"{label}.parquet").write_bytes(wire)

    V2["run_lean"](folder, "MixedTreeRows.lean", checks)
    print(f"Checked four genuine mixed groups, {pages} original V1/V2 pages and two late typed refusals")
    return NATIVE["fingerprints"](authored)


def main():
    pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as scratch:
        assert verify(Path(scratch)) == pins["authored_parquet"]


if __name__ == "__main__":
    main()
