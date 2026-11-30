"""Check original mixed V5 batch descriptors, Boolean bits and logical rows."""

import json
from pathlib import Path
import runpy
import struct
import subprocess
import tempfile

import pyarrow as pa


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BATCH = runpy.run_path(str(HERE.parent / "arrow-recursive-batch-oracle/check.py"))
SCHEMA = BATCH["SCHEMA_ORACLE"]
metadata, read_record, lean_tree, bytes_term, lean_list = (
    BATCH[key] for key in ("metadata", "read_record", "lean_tree", "bytes_term", "lean_list")
)

LEAN = """\
module

meta import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Defs

open Silmaril
open Silmaril.Formats.Arrow.RecursiveSchema (Field LogicalKind)
open Silmaril.Formats.Arrow.RecursiveSchema.Batch

set_option maxRecDepth 8192

private meta structure Expected where
  start : Nat
  next : Nat
  header : Silmaril.Formats.Arrow.RecursiveSchema.Wire.BatchHeader
  slots : Nat
  layouts : List FieldLayout
  physical : Semantics.Observation
  logical : Rows.Observation

private meta def frameMatches {limits : Limits} {schema : Silmaril.Formats.Arrow.RecursiveSchema.Schema LogicalKind}
    {input : KBytes} {offset : Nat} (frame : Frame limits schema input offset) (want : Expected) : Bool :=
  offset == want.start && frame.next == want.next && decide (frame.header = want.header) &&
  frame.layout.fields.next.slots == want.slots && frame.layout.fields.layouts == want.layouts &&
  match Semantics.decode frame, Rows.decode frame with
  | .ok physical, .ok logical => physical == want.physical && logical == want.logical
  | _, _ => false

private meta def tailMatches (limits : Limits) (input : KBytes)
    (schema : Silmaril.Formats.Arrow.RecursiveSchema.Schema LogicalKind) :
    Nat → List Expected → Bool
  | offset, [] =>
    match readFrame limits schema input offset with
    | .error .expectedRecord => true
    | _ => false
  | offset, want :: rest =>
    match readFrame limits schema input offset with
    | .error _ => false
    | .ok frame => frameMatches frame want && tailMatches limits input schema frame.next rest

private meta def sees (input : KBytes) (fields : List (Field LogicalKind))
    (first : Expected) (rest : List Expected) : Bool :=
  match Rows.readFirstFor LogicalKind {} input with
  | .error _ => false
  | .ok (record, rows) =>
    record.schema.fields == fields && rows == first.logical &&
      frameMatches record.batch first && tailMatches {} input record.schema record.batch.next rest

private meta def refuses (limits : Limits) (input : KBytes) (wanted : Rows.Error) : Bool :=
  match Rows.readFirstFor LogicalKind limits input with
  | .error cause => cause == wanted
  | .ok _ => false

private meta def signedRefuses (input : KBytes) (position : Nat) : Bool :=
  match Rows.readFirst {} input with
  | .error cause => cause == .source (.layout (.schema (.field position (.unsupported (.fieldType 6)))))
  | .ok _ => false

private meta def lateRefusal (input : KBytes) (wanted : Rows.Observation) (cause : Rows.Error) : Bool :=
  match Rows.readFirstFor LogicalKind {} input with
  | .error _ => false
  | .ok (first, observed) =>
    observed == wanted &&
    match readFrame {} first.schema input first.batch.next with
    | .error _ => false
    | .ok following =>
      match Rows.decode following with
      | .error actual => actual == cause
      | .ok _ => false
"""


def produce():
    bits = [False, None, True, False, True, True, None, False, False, True, None, True]
    item_type = pa.struct([pa.field("bit", pa.bool_()), pa.field("value", pa.int64(), nullable=False)])
    items = pa.list_(pa.field("entry", item_type))
    shape = pa.struct([pa.field("items", items), pa.field("active", pa.bool_(), nullable=False)])
    schema = pa.schema([pa.field("flag", pa.bool_()), pa.field("shape", shape),
                        pa.field("count", pa.int32(), nullable=False)])
    nested = [
        None if i in (3, 11) else {
            "items": None if i == 2 else [] if i == 4 else [
                None, {"bit": bits[i], "value": -2**63}, {"bit": False, "value": 2**63 - 1}
            ],
            "active": i % 2 == 0,
        }
        for i in range(len(bits))
    ]
    words = [-2**31, 2**31 - 1, *range(len(bits) - 2)]
    batch = pa.record_batch([pa.array(values, type=field.type)
                             for values, field in zip((bits, nested, words), schema, strict=True)], schema=schema)

    def stream(batches):
        sink = pa.BufferOutputStream()
        with pa.ipc.new_stream(sink, schema) as writer:
            for batch in batches:
                writer.write_batch(batch)
        return sink.getvalue().to_pybytes()

    return {"mixed": stream([batch, batch.slice(0, 0)]), "schema_only": stream([]),
            "late": stream([batch, batch])}


def dtype(field):
    kind = field.type
    if pa.types.is_boolean(kind):
        return 6, None, []
    if pa.types.is_struct(kind):
        return 13, None, list(kind)
    if pa.types.is_list(kind):
        return 12, None, [kind.value_field]
    assert pa.types.is_int32(kind) or pa.types.is_int64(kind)
    return 2, kind.bit_width, []


def fields_from_original(ipc, schema):
    data, _ = metadata(ipc)
    target, slot, read_scalar, vector = (SCHEMA[key] for key in ("target", "slot", "read_scalar", "vector"))

    def walk(fields, start, count):
        assert len(fields) == count
        for index, field in enumerate(fields):
            position = target(data, start + 4 * index)
            name = target(data, slot(data, position, 0))
            size = struct.unpack_from("<I", data, name)[0]
            assert data[name + 4:name + 4 + size].decode() == field.name
            assert read_scalar(data, position, 1, "B") == int(field.nullable)
            tag, width, children = dtype(field)
            assert read_scalar(data, position, 2, "B") == tag
            payload = target(data, slot(data, position, 3))
            if tag == 2:
                assert read_scalar(data, payload, 0, "I") == width
                assert read_scalar(data, payload, 1, "B") == 1
            term = {6: ".boolean", 12: "(.wire .list)", 13: "(.wire .struct)"}.get(tag, f"(.wire .int{width})")
            declared = lean_list(item for item, _ in walk(children, *vector(data, position, 5)))
            yield f'.node (some {json.dumps(field.name)}) {str(field.nullable).lower()} {term} {declared}', position

    return list(walk(list(schema), *SCHEMA["root_vector"](data)))


def bit_terms(values):
    return lean_list(str(value).lower() for value in values)


def read_bits(raw, count):
    return [bool(raw[i // 8] & (1 << (i % 8))) for i in range(count)]


def inspect(record, batch):
    nodes, buffers = iter(record.nodes), iter(record.buffers)
    packed = []

    def region(expected):
        offset, length = next(buffers)
        raw = record.body[offset:offset + length]
        assert offset % 8 == 0 and len(raw) == length
        assert raw == (bytes(expected) if expected is not None else b"")
        return (offset, length), raw

    def walk(array, visible):
        node = next(nodes)
        length, nulls = node
        assert node == (len(array), array.null_count) and len(visible) == length
        bitmap, validity_raw = region(array.buffers()[0])
        validity = read_bits(validity_raw, length) if validity_raw else [True] * length
        present = [outer and own for outer, own in zip(visible, validity, strict=True)]
        assert validity.count(False) == nulls and validity == array.is_valid().to_pylist()
        children, payload = [], None
        if pa.types.is_struct(array.type):
            children = [walk(array.field(i), present) for i in range(array.type.num_fields)]
            value = ".struct"
        else:
            payload, raw = region(array.buffers()[1])
            if pa.types.is_list(array.type):
                offsets = list(struct.unpack_from(f"<{length + 1}i", raw))
                assert offsets == array.offsets.to_pylist()
                child_visible = [bit for i, bit in enumerate(present) for _ in range(offsets[i], offsets[i + 1])]
                children = [walk(array.values, child_visible)]
                value = f"(.list #{offsets})"
            elif pa.types.is_boolean(array.type):
                assert len(raw) == (length + 7) // 8
                bits = read_bits(raw, length)
                assert [bit if valid else None for bit, valid in zip(bits, validity, strict=True)] == array.to_pylist()
                value = f"(.boolean {bit_terms(bits)})"
                packed.append((payload, length))
            else:
                assert array.type in (pa.int32(), pa.int64())
                width = array.type.bit_width
                assert len(raw) == length * width // 8
                words = lean_list(f"({word})" for word, in struct.iter_unpack("<i" if width == 32 else "<q", raw))
                value = f"(.int{width} {words})"
        physical = f".node ⟨#{bit_terms(visible)}, #{bit_terms(validity)}⟩ {value} {lean_list(c[1] for c in children)}"
        return (node, bitmap, payload, [c[0] for c in children]), physical

    columns = [walk(array, [True] * record.rows) for array in batch]
    assert next(nodes, None) is None and next(buffers, None) is None
    assert batch.num_rows == record.rows
    layouts = lean_list(lean_tree(column[0]) for column in columns)
    physical = f"⟨{record.rows}, {lean_list(column[1] for column in columns)}⟩"
    return layouts, physical, packed


def logical(batch):
    def cell(kind, value):
        if value is None:
            return "none"
        if pa.types.is_boolean(kind):
            return f"some (.boolean {str(value).lower()})"
        if pa.types.is_struct(kind):
            return f"some (.struct {lean_list(cell(field.type, value[field.name]) for field in kind)})"
        if pa.types.is_list(kind):
            return f"some (.list {lean_list(cell(kind.value_type, item) for item in value)})"
        return f"some (.int{kind.bit_width} ({value}))"

    rows = lean_list(lean_list(cell(field.type, row[field.name]) for field in batch.schema)
                     for row in batch.to_pylist())
    return f"⟨{batch.num_rows}, {rows}⟩"


def check_frames(ipc):
    batches = pa.ipc.open_stream(ipc)
    fields = fields_from_original(ipc, batches.schema)
    _, at = metadata(ipc)
    frames = []
    for batch in batches:
        record = read_record(ipc, at)
        layouts, physical, packed = inspect(record, batch)
        if record.rows:
            assert any(count > 8 and extent > 1 for (_, extent), count in packed)
        else:
            assert all(count == 0 and extent == 0 for (_, extent), count in packed)
        header = (f"⟨{len(record.body)}, {record.rows}, {record.node_start}, {len(record.nodes)}, "
                  f"{record.buffer_start}, {len(record.buffers)}⟩")
        slots = sum(length for length, _ in record.nodes)
        frames.append(f"⟨{at}, {record.end}, {header}, {slots}, {layouts}, {physical}, {logical(batch)}⟩")
        at = record.end
    assert ipc[at:] == b"\xff\xff\xff\xff\x00\x00\x00\x00"
    return fields, frames


def verify(folder):
    genuine = produce()
    fields, frames = check_frames(genuine["mixed"])
    assert len(frames) == 2
    _, at = metadata(genuine["mixed"])
    original = read_record(genuine["mixed"], at)
    assert original.nodes[0] == (12, 3) and original.buffers[1][1] == 2
    edit = BATCH["edit_record"]
    short = edit(genuine["mixed"], original, original.buffer_start + 16 + 8, "q", 1)
    long = edit(genuine["mixed"], original, original.buffer_start + 16 + 8, "q", 3)
    wrong_length = edit(genuine["mixed"], original, original.node_start, "q", 11)
    late = read_record(genuine["late"], at)
    following = read_record(genuine["late"], late.end)
    wrong_nulls = edit(genuine["late"], following, following.node_start + 8, "q", 0)
    assert wrong_nulls[:late.end] == genuine["late"][:late.end]
    authored = {"short_boolean": short, "long_boolean": long, "boolean_node_length": wrong_length,
                "late_boolean_null_count": wrong_nulls}
    checks = [
        f"#guard sees {bytes_term(genuine['mixed'])} {lean_list(field for field, _ in fields)} {frames[0]} [{frames[1]}]",
        f"#guard signedRefuses {bytes_term(genuine['mixed'])} {fields[0][1]}",
        f"#guard refuses {{}} {bytes_term(genuine['schema_only'])} (.source (.layout .expectedRecord))",
        f"#guard refuses {{}} {bytes_term(short)} (.source (.layout (.payloadExtent 1 2 1)))",
        f"#guard refuses {{}} {bytes_term(long)} (.source (.layout (.payloadExtent 1 2 3)))",
        f"#guard refuses {{}} {bytes_term(wrong_length)} (.source (.layout (.nodeLength 0 12 11)))",
        f"#guard refuses {{ slots := 11 }} {bytes_term(genuine['mixed'])} (.source (.layout (.slots 0)))",
        f"#guard lateRefusal {bytes_term(wrong_nulls)} {logical(pa.ipc.open_stream(genuine['late']).read_next_batch())} "
        "(.source (.nullCount 0 0 3))",
    ]
    driver = folder / "Check.lean"
    driver.write_text("\n".join([LEAN, *checks]) + "\n", encoding="utf-8")
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", str(driver)],
                   cwd=ROOT, check=True)
    print("Checked original mixed V5 descriptors, packed values and nested rows, a zero-row batch and seven typed refusals")
    fingerprint = BATCH["fingerprint"]
    return {"pyarrow": pa.__version__, "genuine_ipc": {name: fingerprint(data) for name, data in genuine.items()},
            "authored_ipc": {name: fingerprint(data) for name, data in authored.items()}}


def main():
    pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as scratch:
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
