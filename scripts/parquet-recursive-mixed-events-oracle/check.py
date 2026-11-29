"""Compare mixed recursive Arrow Events to PyArrow's original Parquet groups."""

from copy import deepcopy
import json
from pathlib import Path
import runpy
import tempfile

import pyarrow as pa
import pyarrow.parquet as pq
from thrift.Thrift import TType


HERE = Path(__file__).resolve().parent
ROW_DIR = HERE.parent / "parquet-recursive-mixed-rows-oracle"
ROWS = runpy.run_path(str(ROW_DIR / "check.py"))
MIXED, V2, NATIVE, FRAMING, lst = (ROWS[key] for key in ("MIXED", "V2", "NATIVE", "FRAMING", "lst"))
SIGNED_EVENTS = runpy.run_path(str(HERE.parent / "parquet-recursive-tree-events-oracle/check.py"))
LEAN = (SIGNED_EVENTS["LEAN"]
        .replace("Tree.Rows.Events.Defs", "Tree.Mixed.Rows.Events.Defs")
        .replace("open RecursiveSchema.Tree", "open RecursiveSchema.Tree.Mixed")
        .replace("(Field)", "(Field LogicalKind)")
        .replace("(Signature declarations eraseBatch)", "(declarations eraseBatch)\nopen Rows.Events (Signature)")
        .replace("× Field)", "× Field LogicalKind)")
        .replace("| direct | full | reverse | first | empty", "| direct | full | reverse | first | duplicate | empty")
        .replace("  | .empty =>", "  | .duplicate => .ofArray ((List.finRange source.width).reverse ++\n"
                "      (List.finRange source.width).reverse.take 1).toArray\n  | .empty =>")
        .replace(".full, .reverse, .first, .empty]", ".full, .reverse, .first, .duplicate, .empty]"))


def declared_field(field):
    dtype = field.type
    children = []
    if pa.types.is_boolean(dtype):
        kind = ".boolean"
    elif pa.types.is_int32(dtype) or pa.types.is_int64(dtype):
        kind = f"(.wire .{dtype})"
    elif pa.types.is_struct(dtype):
        kind = "(.wire .struct)"
        children = list(dtype)
    else:
        assert pa.types.is_list(dtype)
        kind = "(.wire .list)"
        children = [dtype.value_field]
    return (f'.node (some {json.dumps(field.name)}) {str(field.nullable).lower()} '
            f'{kind} {lst(declared_field(child) for child in children)}')


def append_views(lines, label, schema, groups, terminal):
    full = list(range(len(schema)))
    views = {"direct": full, "full": full, "reverse": full[::-1], "first": full[:1],
             "duplicate": full[::-1] + full[-1:], "empty": []}
    for view, indices in views.items():
        fields = [schema[index] for index in indices]
        declaration = lst(f'(some {json.dumps(field.name)}, {declared_field(field)})' for field in fields)
        batches = lst(ROWS["observation_term"](rows, fields) for rows in groups)
        lines.append(f'  check (← load folder "{label}") .{view} {declaration} {batches} ({terminal})')


def physical_zero_group(wire):
    footer = NATIVE["metadata"](wire)
    thrift = FRAMING["THRIFT"]
    groups = thrift["list_field"](footer, 4)
    empty = deepcopy(groups[0])
    empty[3] = TType.I64, 0
    groups.insert(1, empty)
    raw = FRAMING["raw_chunks"](wire)
    chunks = {}
    for column in range(len(thrift["list_field"](groups[0], 1))):
        chunks[0, column] = raw[0, column]
        chunks[2, column] = raw[1, column]
        meta = thrift["column_metadata"](footer, 1, column)
        meta[5] = TType.I64, 0
        meta.pop(12, None)
        header, _ = FRAMING["header_body"](raw[0, column][0])
        assert header[1][1] == 3
        info = header[8][1]
        for index in (1, 2, 3, 5, 6):
            info[index] = TType.I32, 0
        info[7] = TType.BOOL, False
        info.pop(8, None)
        chunks[1, column] = [FRAMING["encode"](header, b"")]
    reframed = FRAMING["repack"](wire, chunks, footer)
    for (group, _), meta, lo, hi in V2["columns"](reframed):
        if group == 1:
            assert lo < hi and meta[5][1] == 0
            [(_, header, _, body)] = list(ROWS["FRAMES"](reframed, lo, hi))
            assert body == b"" and all(header[8][1][i][1] == 0 for i in (1, 2, 3, 5, 6))
    return reframed


def fixtures():
    leaf_pins = json.loads((ROWS["LEAF_DIR"] / "fixtures.json").read_text(encoding="utf-8"))
    row_pins = json.loads((ROW_DIR / "fixtures.json").read_text(encoding="utf-8"))
    schema, groups = MIXED["schema_and_rows"]()
    write = MIXED["BOOL"]["write"]
    genuine = {f"v{version}": write(schema, groups, version) for version in (1, 2)}
    assert NATIVE["fingerprints"](genuine) == {name: leaf_pins["genuine_parquet"][name] for name in genuine}
    topology, disagreement = ROWS["topology_control"](genuine["v1"], groups[1])
    crc, checksum = ROWS["crc_control"](genuine["v2"])
    assert NATIVE["fingerprints"]({"late_shared_presence": topology}) == row_pins["authored_parquet"]
    assert NATIVE["fingerprints"]({"late_boolean_crc": crc}) == leaf_pins["authored_parquet"]
    zero = physical_zero_group(genuine["v2"])
    schema_only = write(schema, [], 2)
    controls = {
        "late_shared_presence": (topology, disagreement),
        "late_boolean_crc": (crc, checksum),
    }

    expected_groups = {"v1": groups, "v2": groups, "physical_zero_group": [groups[0], [], groups[1]],
                       "schema_only": []}
    accepted = genuine | {"physical_zero_group": zero, "schema_only": schema_only}
    rejected = write(schema.set(1, pa.field("counter", pa.float64())), groups, 2)
    assert NATIVE["fingerprints"]({"double": rejected})["double"] == leaf_pins["genuine_parquet"]["double"]
    return schema, accepted, expected_groups, controls, rejected


def verify(folder):
    schema, accepted, expected_groups, controls, rejected = fixtures()
    cases = [LEAN]
    for name, wire in accepted.items():
        (folder / f"{name}.parquet").write_bytes(wire)
        opened = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
        assert opened.schema_arrow.equals(schema, check_metadata=True)
        observed = [opened.read_row_group(i).to_pylist() for i in range(opened.num_row_groups)]
        assert observed == expected_groups[name]
        append_views(cases, name, opened.schema_arrow, observed, ".eos")

    for name, (wire, error) in controls.items():
        (folder / f"{name}.parquet").write_bytes(wire)
        opened = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
        prefix = opened.read_row_group(0).to_pylist()
        assert opened.num_row_groups == 2 and prefix == expected_groups["v1"][0]
        append_views(cases, name, opened.schema_arrow, [prefix], f".readError (.group 1 {error})")

    (folder / "unsupported_double.parquet").write_bytes(rejected)
    cases.append('  refuseOpen (← load folder "unsupported_double") (.original (.physical ⟨2, ["counter"]⟩ .double))')
    V2["run_lean"](folder, "MixedTreeEvents.lean", cases)
    print("Checked seven original groups, schema-only EOS and three typed refusals under six ordered views")
    return {
        "genuine_parquet": NATIVE["fingerprints"]({"schema_only": accepted["schema_only"]}),
        "authored_parquet": NATIVE["fingerprints"]({"physical_zero_group": accepted["physical_zero_group"]}),
    }


def main():
    pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as scratch:
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
