"""Compare the checked recursive Binary batch with independent V5 wire and PyArrow reads."""

import json
from pathlib import Path
import platform
import runpy
import struct
import subprocess
import tempfile

import pyarrow as pa


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SCHEMA = runpy.run_path(str(HERE.parent / "arrow-recursive-binary-schema-oracle/check.py"))
BATCH = runpy.run_path(str(HERE.parent / "arrow-recursive-batch-oracle/check.py"))
metadata, read_record, edit_record = (BATCH[key] for key in ("metadata", "read_record", "edit_record"))
lean_list, field_term = (SCHEMA[key] for key in ("lean_list", "field_term"))
EOS = b"\xff\xff\xff\xff\x00\x00\x00\x00"


LEAN = """
module

public meta import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch.Defs
public meta import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Defs

open Silmaril
open Silmaril.Formats.Arrow.RecursiveSchema (Field LogicalKind)
open Silmaril.Formats.Arrow.RecursiveSchema.Batch (FieldLayout)
open Silmaril.Formats.Arrow.RecursiveSchema.Binary (Kind Schema)
open Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch

set_option maxRecDepth 8192

private meta abbrev Common := Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics.Payload
private meta abbrev Column (P : Type) := Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics.Column P
private meta abbrev Octets := List (Option (List UInt8))

private meta def octets : Column Payload → Column (Sum Common Octets)
  | .node presence payload children =>
    .node presence (match payload with
      | .standard payload => .inl payload
      | .binary values => .inr (values.map (Option.map KBytes.toList))) (children.map octets)

private meta structure Expected where
  start : Nat
  next : Nat
  header : Silmaril.Formats.Arrow.RecursiveSchema.Wire.BatchHeader
  slots : Nat
  layouts : List (FieldLayout Layout.Payload)
  columns : List (Column (Sum Common Octets))

private meta def check {limits : Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    (frame : Frame limits schema input offset) (observed : Observation) (want : Expected) : IO Unit := do
  let layouts : List (FieldLayout Layout.Payload) := frame.layout.fields.layouts
  unless offset == want.start && frame.next == want.next && decide (frame.header = want.header) &&
      frame.layout.fields.next.slots == want.slots && layouts == want.layouts &&
      observed.rowCount == want.header.rowCount && observed.columns.map octets == want.columns do
    throw (IO.userError s!"batch at {offset} differs from original metadata or observed values")

private meta def load (folder : System.FilePath) (name : String) : IO KBytes := do
  let bytes ← IO.FS.readBinFile (folder / (name ++ ".arrows"))
  return KBytes.ofChunks 1 bytes.size (bytes.data.toList.map UInt8.toNat)

private meta def accepts (limits : Limits) (input : KBytes) (fields : List (Field Kind))
    (firstExpected zeroExpected : Expected) : IO Unit := do
  let .ok (first, observed) := readFirst limits input |
    let .error cause := readFirst limits input | throw (IO.userError "unexpected result")
    throw (IO.userError s!"unexpected initial refusal {repr cause}")
  unless first.schema.fields == fields do throw (IO.userError "ordered declaration differs")
  check first.batch observed firstExpected
  let .ok (zero, observed) := readFrame limits first.schema input first.batch.next |
    let .error cause := readFrame limits first.schema input first.batch.next |
      throw (IO.userError "unexpected result")
    throw (IO.userError s!"unexpected zero-row refusal {repr cause}")
  check zero observed zeroExpected
  let .error (.layout .expectedRecord) := readFrame limits first.schema input zero.next |
    throw (IO.userError "the second frame did not stop at EOS")

private meta def refuses (limits : Limits) (input : KBytes) (wanted : Error) : IO Unit := do
  let .error cause := readFirst limits input | throw (IO.userError "expected typed refusal")
  unless cause = wanted do throw (IO.userError s!"expected {repr wanted}, got {repr cause}")

private meta def previous (input : KBytes) (position : Nat) : IO Unit := do
  let wanted : Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Error :=
    .source (.layout (.schema (.field position (.unsupported (.fieldType 4)))))
  let .error signed := Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.readFirst {} input |
    throw (IO.userError "signed profile admitted Binary")
  let .error mixed := Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.readFirstFor LogicalKind {} input |
    throw (IO.userError "Boolean/signed profile admitted Binary")
  unless signed = wanted ∧ mixed = wanted do throw (IO.userError "predecessor refusals differ")

public meta def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def produce():
    schema = SCHEMA["fixture_schema"]()
    packet = schema.field("packet").type
    entries = packet.field("entries").type
    items = entries.value_type
    item = pa.StructArray.from_arrays(
        [
            pa.array([None, b"", b"hidden struct", b"hidden list", b"\x00\xff", b"x", None,
                      b"hidden packet", b"", b"last"], pa.binary()),
            pa.array([False, True, False, True, False, True, False, True, False, True]),
            pa.array([-2**31, 2**31 - 1, None, 21, 7, -1, None, 9, 10, None], pa.int32()),
        ],
        fields=list(items),
        mask=pa.array([False, False, True, False, False, False, False, False, False, False]),
    )
    entry_list = pa.ListArray.from_arrays(
        pa.array([0, 3, 4, 7, 7, 8, 10], pa.int32()), item, type=entries,
    )
    packets = pa.StructArray.from_arrays(
        [
            entry_list,
            pa.array([b"", b"hidden required", b"row", b"\xff", None, b"final"], pa.binary()),
            pa.array([-2**63, 2**63 - 1, 0, 4, -1, 27], pa.int64()),
        ],
        fields=list(packet),
        mask=pa.array([False, True, False, False, True, False]),
    )
    tail = pa.ListArray.from_arrays(
        pa.array([0, 0, 2, 2, 3, 3, 5], pa.int32()),
        pa.array([b"hidden in null list", b"", b"", b"\x80", b"tail"], pa.binary()),
        type=schema.field("tail").type,
        mask=pa.array([False, True, False, False, True, False]),
    )
    batch = pa.record_batch([packets, tail, pa.array([False, None, True, False, None, True])], schema=schema)

    def emit(batches, *, options=None):
        sink = pa.BufferOutputStream()
        with pa.ipc.new_stream(sink, schema, options=options) as stream:
            for record in batches:
                stream.write_batch(record)
        return sink.getvalue().to_pybytes()

    return {
        "nested": emit([batch, batch.slice(0, 0)]),
        "schema_only": emit([]),
        "compressed": emit([batch], options=pa.ipc.IpcWriteOptions(compression="lz4")),
    }


def bools(values):
    return lean_list(str(bit).lower() for bit in values)


def bits(raw, length):
    return [bool(raw[i // 8] & (1 << (i % 8))) for i in range(length)]


def descriptor(buffer):
    return f"⟨{buffer[0]}, {buffer[1]}⟩"


def inspect(record, batch, *, omitted=False):
    """Read every original FieldNode and Buffer once in schema preorder."""
    descriptors = iter(enumerate(record.buffers))
    nodes = iter(enumerate(record.nodes))
    previous_end = 0
    binary_windows = []

    def region(expected, *, omit_this=False):
        nonlocal previous_end
        index, buffer = next(descriptors)
        offset, length = buffer
        raw = record.body[offset:offset + length]
        assert previous_end <= offset and offset % 8 == 0 and len(raw) == length
        previous_end = offset + length
        if not omit_this:
            assert raw == (bytes(expected) if expected is not None else b"")
        return index, buffer, raw

    def walk(array, visible):
        number, (length, nulls) = next(nodes)
        assert (len(array), array.null_count) == (length, nulls)
        assert len(visible) == length
        _, validity, raw = region(array.buffers()[0])
        valid = bits(raw, length) if raw else [True] * length
        assert valid.count(False) == nulls and valid == array.is_valid().to_pylist()
        present = [outer and own for outer, own in zip(visible, valid, strict=True)]
        children = []
        layout = "(.standard none)"
        kind = array.type
        if pa.types.is_struct(kind):
            children = [walk(array.field(i), present) for i in range(kind.num_fields)]
            payload = "(.inl .struct)"
            visible_values = [
                {field.name: child[2][i] for field, child in zip(kind, children, strict=True)}
                if is_present else None for i, is_present in enumerate(present)
            ]
        elif pa.types.is_binary(kind):
            buffer_index, offsets, raw = region(array.buffers()[1], omit_this=omitted)
            _, data, contents = region(array.buffers()[2])
            words = list(struct.unpack_from(f"<{length + 1}i", raw)) if raw else []
            if words:
                assert len(words) == length + 1 and 0 <= words[0] <= words[-1] <= len(contents)
                assert all(lo <= hi for lo, hi in zip(words, words[1:]))
            else:
                assert length == 0 and data[1] == 0
            physical = [contents[lo:hi] for lo, hi in zip(words, words[1:])]
            expected = array.to_pylist()
            assert [value if bit else None for value, bit in zip(physical, valid, strict=True)] == expected
            visible_values = [value if bit else None for value, bit in zip(physical, present, strict=True)]
            binary_windows.append((number, buffer_index, offsets, data, words, physical, visible, valid))
            values = lean_list("none" if value is None else f"some {list(value)}" for value in visible_values)
            payload = f"(.inr {values})"
            layout = f"(.binary {descriptor(offsets)} {descriptor(data)})"
        else:
            _, buffer, raw = region(array.buffers()[1])
            layout = f"(.standard (some {descriptor(buffer)}))"
            if pa.types.is_list(kind):
                endpoints = list(struct.unpack_from(f"<{length + 1}i", raw))
                assert endpoints == array.offsets.to_pylist() and endpoints[0] == 0
                child_visibility = [bit for i, bit in enumerate(present)
                                    for _ in range(endpoints[i], endpoints[i + 1])]
                children = [walk(array.values, child_visibility)]
                visible_values = [children[0][2][endpoints[i]:endpoints[i + 1]] if bit else None
                                  for i, bit in enumerate(present)]
                payload = f"(.inl (.list #{endpoints}))"
            elif pa.types.is_boolean(kind):
                assert len(raw) == (length + 7) // 8
                physical = bits(raw, length)
                visible_values = [value if bit else None for value, bit in zip(physical, present, strict=True)]
                payload = f"(.inl (.boolean {bools(physical)}))"
            else:
                width = kind.bit_width
                assert width in (32, 64) and len(raw) == length * width // 8
                physical = [value for value, in struct.iter_unpack("<i" if width == 32 else "<q", raw)]
                visible_values = [value if bit else None for value, bit in zip(physical, present, strict=True)]
                words = lean_list(f"({value})" for value in physical)
                payload = f"(.inl (.int{width} {words}))"
        assert visible_values == [value if bit else None
                                  for value, bit in zip(array.to_pylist(), visible, strict=True)]
        layout = (f".field ⟨{length}, {nulls}⟩ {descriptor(validity)} {layout} "
                  f"{lean_list(child[0] for child in children)}")
        column = (f".node ⟨#{bools(visible)}, #{bools(valid)}⟩ {payload} "
                  f"{lean_list(child[1] for child in children)}")
        return layout, column, visible_values

    columns = [walk(array, [True] * record.rows) for array in batch]
    assert next(nodes, None) is None and next(descriptors, None) is None
    assert batch.num_rows == record.rows
    header = (f"⟨{len(record.body)}, {record.rows}, {record.node_start}, {len(record.nodes)}, "
              f"{record.buffer_start}, {len(record.buffers)}⟩")
    slots = sum(length for length, _ in record.nodes)
    layouts = lean_list(column[0] for column in columns)
    observed = lean_list(column[1] for column in columns)
    return f"⟨{record.start}, {record.end}, {header}, {slots}, {layouts}, {observed}⟩", binary_windows


def verify(folder):
    genuine = produce()
    ipc = genuine["nested"]
    with pa.ipc.open_stream(ipc) as reader:
        schema = reader.schema
        batches = list(reader)
    assert len(batches) == 2 and [batch.num_rows for batch in batches] == [6, 0]
    original, start = metadata(ipc)
    fields = lean_list(field_term(SCHEMA["pyarrow_field"](field)) for field in schema)
    root = SCHEMA["root_vector"](original)
    declarations = list(SCHEMA["original_fields"](original, *root, (4, 6, 12, 13)))
    assert [entry[0] for entry in declarations] == list(map(SCHEMA["pyarrow_field"], schema))
    first_binary = next(position for _, position, tag, _ in
                        SCHEMA["all_nodes"](original, declarations) if tag == 4)
    record = read_record(ipc, start)
    zero = read_record(ipc, record.end)
    assert ipc[zero.end:] == EOS
    first, windows = inspect(record, batches[0])
    zero_expected, zero_windows = inspect(zero, batches[1])
    assert len(windows) == len(zero_windows) == 3
    assert any(value and not seen for *_, values, visible, _ in windows
               for value, seen in zip(values, visible, strict=True))
    assert any(value == b"" and seen and valid for *_, values, visible, validity in windows
               for value, seen, valid in zip(values, visible, validity, strict=True))
    assert any(seen and not valid for *_, visible, validity in windows
               for seen, valid in zip(visible, validity, strict=True))

    node, index, offsets, data, words, _, _, _ = windows[0]
    required_node = windows[1][0]
    assert windows[1][-2][4] is False and windows[1][-1][4] is False
    parent_bitmap = record.buffers[0][0]
    reached_required_null = BATCH["edit_body"](
        ipc, record, parent_bitmap, "B", record.body[parent_bitmap] ^ (1 << 3) ^ (1 << 4),
    )

    def edit_word(slot, value):
        edited = bytearray(ipc)
        struct.pack_into("<i", edited, record.body_start + offsets[0] + 4 * slot, value)
        return bytes(edited)

    def edit_descriptor(frame, ordinal, member, value, source=ipc):
        return edit_record(source, frame, frame.buffer_start + 16 * ordinal + member, "q", value)

    all_omitted = ipc
    for _, ordinal, _offsets, _data, _words, *_ in zero_windows:
        all_omitted = edit_descriptor(read_record(all_omitted, record.end), ordinal, 8, 0, all_omitted)
    omitted_zero = read_record(all_omitted, record.end)
    omitted_expected, omitted_windows = inspect(omitted_zero, batches[1], omitted=True)
    assert all(window[2][1] == 0 and not window[4] for window in omitted_windows)

    authored = {
        "negative_hidden_endpoint": edit_word(3, -1),
        "descending_endpoint": edit_word(4, words[3] - 1),
        "outside_payload": edit_word(1, data[1] + 1),
        "short_offsets": edit_descriptor(record, index, 8, 4 * len(words) - 1),
        "data_region": edit_descriptor(record, index + 1, 0, len(record.body) + 8),
        "wrong_null_count": edit_record(ipc, record, record.node_start + 16 * node + 8, "q", 0),
        "reached_required_null": reached_required_null,
        "omitted_zero_offsets": all_omitted,
    }
    errors = {
        "negative_hidden_endpoint": f".binary {node} (.offsetNegative 3 4294967295)",
        "descending_endpoint": f".binary {node} (.offsetDescending 4 {words[3]} {words[3] - 1})",
        "outside_payload": f".binary {node} (.offsetOutsideData 1 {data[1] + 1} {data[1]})",
        "short_offsets": f".layout (.payloadExtent {index} {4 * len(words)} {4 * len(words) - 1})",
        "data_region": f".layout (.region {index + 1})",
        "wrong_null_count": f".semantics (.nullCount {node} 0 {record.nodes[node][1]})",
        "reached_required_null": f".semantics (.requiredNull {required_node} 4)",
        "schema_only": ".layout .expectedRecord",
        "compressed": ".layout (.metadata (.unsupported .compression))",
    }
    slots = sum(length for length, _ in record.nodes)
    code = [
        f'  accepts {{ slots := {slots}, schema.ipc.fields := {len(record.nodes)} }} '
        f'(← load folder "nested") {fields} {first} {zero_expected}',
        f'  accepts {{}} (← load folder "omitted_zero_offsets") {fields} {first} {omitted_expected}',
        *(f'  refuses {{}} (← load folder "{name}") ({cause})' for name, cause in errors.items()),
        f'  refuses {{ slots := {slots - 1} }} (← load folder "nested") (.layout (.slots {len(record.nodes) - 1}))',
        f'  refuses {{ schema.ipc.rows := {record.rows - 1} }} '
        '(← load folder "nested") (.layout (.metadata (.limit .rows)))',
        f'  refuses {{ schema.ipc.metadataBytes := {len(original) - 1} }} '
        '(← load folder "nested") (.layout (.schema (.envelope (.limit .metadataBytes))))',
        f'  refuses {{ schema.ipc.bodyBytes := {len(record.body) - 1} }} '
        '(← load folder "nested") (.layout (.body (.limit .bodyBytes)))',
        f'  previous (← load folder "nested") {first_binary}',
    ]
    for name, data in (genuine | authored).items():
        (folder / f"{name}.arrows").write_bytes(data)
    driver = folder / "BinaryBatch.lean"
    driver.write_text("\n".join([LEAN, *code]), encoding="utf-8")
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                    "--run", str(driver), str(folder)], cwd=ROOT, check=True)
    print(f"Checked {len(record.nodes)} original nodes per frame, {len(windows)} Binary columns, "
          f"two zero-row offset conventions, {len(errors) + 4} typed refusals and both predecessor admissions")
    fingerprint = SCHEMA["fingerprint"]
    return {
        "producer": {"cpython": platform.python_version(), "pyarrow": pa.__version__},
        "genuine_ipc": {name: fingerprint(data) for name, data in genuine.items()},
        "authored_ipc": {name: fingerprint(data) for name, data in authored.items()},
    }


def main():
    pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as scratch:
        assert platform.python_implementation() == "CPython"
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
