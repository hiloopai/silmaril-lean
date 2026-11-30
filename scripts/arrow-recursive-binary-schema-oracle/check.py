"""Check the recursive Binary Schema frame against pinned genuine PyArrow."""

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
BASE = runpy.run_path(str(HERE.parent / "arrow-recursive-schema-oracle/check.py"))
metadata, root_vector, original_fields, target, slot, vector, scalar, fingerprint = (
    BASE[key] for key in ("metadata", "root_vector", "original_fields", "target", "slot", "vector", "scalar", "fingerprint")
)


LEAN = """
module

import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Defs
meta import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Defs

open Silmaril Silmaril.Formats.Arrow.RecursiveSchema

example : True := by
  fail_if_success have _ : IpcKind Binary.Kind := inferInstance
  trivial

private def load (folder : System.FilePath) (name : String) : IO KBytes := do
  let bytes ← IO.FS.readBinFile (folder / (name ++ ".arrows"))
  return KBytes.ofChunks 1 bytes.size (bytes.data.toList.map UInt8.toNat)

private structure LocalField where
  word : Nat
  position : Nat
  tag : Nat
  expected : Wire.FieldHeader Binary.Kind

private def hasValue {ε α : Type} [DecidableEq α] (actual : Except ε α) (expected : α) : Bool :=
  match actual with
  | .ok value => decide (value = expected)
  | .error _ => false

private def check (limits : Limits) (input : KBytes) (expected : List (Field Binary.Kind))
    (next : Nat) (root : Nat × Nat) (locals : List LocalField) : IO Unit := do
  let .ok (schema, stop) := Binary.readFrame limits input |
    throw (IO.userError s!"binary schema read failed: {repr (Binary.readFrame limits input)}")
  unless schema.fields == expected && stop == next do
    throw (IO.userError "wrong recursive declaration or metadata extent")
  let metadata := input.slice 8 (stop - 8)
  let .ok standalone := Binary.readMessage limits metadata |
    throw (IO.userError "raw padded schema failed")
  unless standalone.fields == expected && hasValue (Wire.rootFields limits.ipc metadata) root do
    throw (IO.userError "wrong raw declaration or original root vector")
  for entry in locals do
    unless hasValue (Wire.fieldOffset metadata entry.word) entry.position &&
        hasValue (Wire.fieldTypeTag metadata entry.position) entry.tag &&
        hasValue (Binary.header metadata entry.position) entry.expected do
      throw (IO.userError s!"wrong original field at {entry.position}")

private def refusal (limits : Limits) (input : KBytes) (wanted : Error) : IO Unit := do
  let .error cause := Binary.readFrame limits input |
    throw (IO.userError "expected typed schema refusal")
  unless cause = wanted do throw (IO.userError s!"expected {repr wanted}, got {repr cause}")

private def previous (input : KBytes) (position : Nat) : IO Unit := do
  let wanted : Error := .field position (.unsupported (.fieldType 4))
  let .error signed := readFrame {} input | throw (IO.userError "signed profile admitted Binary")
  let .error mixed := readFrameFor LogicalKind {} input | throw (IO.userError "mixed profile admitted Binary")
  unless signed = wanted ∧ mixed = wanted do throw (IO.userError "previous typed refusals changed")

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def stream(schema, empty_batch=False, *, options=None):
    return BASE["stream"](pa, schema, empty_batch=empty_batch, options=options)


def fixture_schema():
    item = pa.struct([
        pa.field("opaque", pa.binary()),
        pa.field("flag", pa.bool_(), nullable=False),
        pa.field("small", pa.int32()),
    ])
    return pa.schema([
        pa.field("packet", pa.struct([
            pa.field("entries", pa.list_(pa.field("élément", item)), nullable=False),
            pa.field("bytes", pa.binary(), nullable=False),
            pa.field("sequence", pa.int64(), nullable=False),
        ])),
        pa.field("tail", pa.list_(pa.field("value", pa.binary(), nullable=False))),
        pa.field("active", pa.bool_()),
    ])


def selected_type(field):
    kind = field.type
    if pa.types.is_struct(kind):
        return 13, None, list(kind)
    if pa.types.is_list(kind):
        return 12, None, [kind.value_field]
    if pa.types.is_binary(kind):
        return 4, None, []
    if pa.types.is_boolean(kind):
        return 6, None, []
    assert pa.types.is_int32(kind) or pa.types.is_int64(kind)
    return 2, kind.bit_width, []


def pyarrow_field(field):
    tag, width, children = selected_type(field)
    return field.name, field.nullable, tag, width, list(map(pyarrow_field, children))


def kind_term(tag, width):
    return {2: f"(.wire .int{width})", 4: ".binary", 6: ".boolean",
            12: "(.wire .list)", 13: "(.wire .struct)"}[tag]


def lean_list(parts):
    return "[" + ", ".join(parts) + "]"


def field_term(field):
    name, nullable, tag, width, children = field
    return (f".node (some {json.dumps(name, ensure_ascii=False)}) {str(nullable).lower()} "
            f"{kind_term(tag, width)} {lean_list(map(field_term, children))}")


def all_nodes(data, fields, depth=1):
    for (name, nullable, tag, width, _), word, position, (start, count), children in fields:
        payload = target(data, slot(data, position, 3))
        if tag != 2:
            vtable = payload - scalar(data, payload, "i")
            assert scalar(data, vtable, "H") == 4
        term = (f"⟨{word}, {position}, {tag}, ⟨some {json.dumps(name, ensure_ascii=False)}, "
                f"{str(nullable).lower()}, {kind_term(tag, width)}, {start}, {count}⟩⟩")
        yield depth, position, tag, term
        yield from all_nodes(data, children, depth + 1)


def nested_profile(kind, *, field_metadata=None):
    inner = pa.field("value", kind, metadata=field_metadata)
    return pa.schema([pa.field("box", pa.struct([inner]))])


def edit(wire, position, code, value):
    changed = bytearray(wire)
    struct.pack_into("<" + code, changed, 8 + position, value)
    return bytes(changed)


def verify(folder):
    schema = fixture_schema()
    genuine = {"nested": stream(schema, empty_batch=True),
               "schema_only": stream(schema),
               "empty": stream(pa.schema([]))}
    unsupported = {
        "large_binary": (nested_profile(pa.large_binary()), ".unsupported (.fieldType 19)"),
        "binary_view": (nested_profile(pa.binary_view()), ".unsupported (.fieldType 23)"),
        "fixed_size_binary": (nested_profile(pa.binary(3)), ".unsupported (.fieldType 15)"),
        "utf8": (nested_profile(pa.string()), ".unsupported (.fieldType 5)"),
        "large_utf8": (nested_profile(pa.large_string()), ".unsupported (.fieldType 20)"),
        "dictionary": (nested_profile(pa.dictionary(pa.int32(), pa.binary())), ".unsupported .dictionary"),
        "extension_metadata": (nested_profile(pa.binary(), field_metadata={b"ARROW:extension:name": b"opaque.test"}),
                               ".unsupported .customMetadata"),
    }
    code = [LEAN]
    main_locals = []
    for label in ("nested", "schema_only", "empty"):
        source = genuine[label]
        reader = pa.ipc.open_stream(source)
        declared = list(map(pyarrow_field, reader.schema))
        assert [batch.num_rows for batch in reader] == ([0] if label == "nested" else [])
        data, end = metadata(source)
        start, count = root_vector(data)
        decoded = list(original_fields(data, start, count, (4, 6, 12, 13)))
        assert [entry[0] for entry in decoded] == declared
        local = list(all_nodes(data, decoded))
        total = len(local)
        depth = max((level for level, _, _, _ in local), default=0)
        bounds = f"{{ depth := {depth}, ipc.fields := {total} }}"
        code.append(f'  check {bounds} (← load folder "{label}") {lean_list(map(field_term, declared))} '
                    f'{end} ({start}, {count}) {lean_list(term for _, _, _, term in local)}')
        if label == "nested":
            main_locals = local

    for label, (declared, error) in unsupported.items():
        source = stream(declared)
        genuine[label] = source
        data, _ = metadata(source)
        start, _ = root_vector(data)
        child_start, _ = vector(data, target(data, start), 5)
        position = target(data, child_start)
        code.append(f'  refusal {{}} (← load folder "{label}") (.field {position} ({error}))')

    source = genuine["nested"]
    data, end = metadata(source)
    start, _ = root_vector(data)
    parent = target(data, start)
    _, count = vector(data, parent, 5)
    binary_at = next(position for _, position, tag, _ in main_locals if tag == 4)
    int_at = next(position for _, position, tag, _ in main_locals if tag == 2)
    child_start, _ = vector(data, parent, 5)
    authored = {
        "binary_arity": edit(source, slot(data, parent, 2), "B", 4),
        "nonempty_type_table": edit(source, slot(data, int_at, 2), "B", 4),
        "missing_type_table": edit(source, slot(data, binary_at, 3), "I", 0),
        "bad_child_offset": edit(source, child_start, "I", 0),
        "truncated_metadata": source[:end - 1],
        "record_at_start": source[end:],
    }
    errors = {
        "binary_arity": f".binaryArity {parent} {count}",
        "nonempty_type_table": f".field {int_at} (.unsupported .unknownMetadataSlots)",
        "missing_type_table": f".field {binary_at} (.malformed .flatbuffer)",
        "bad_child_offset": f".offset {child_start} (.malformed .flatbuffer)",
        "truncated_metadata": ".envelope (.malformed .truncated)",
        "record_at_start": ".metadata (.unsupported (.messageKind 3))",
    }
    for label, error in errors.items():
        code.append(f'  refusal {{}} (← load folder "{label}") ({error})')
    max_depth = max(depth for depth, _, _, _ in main_locals)
    first_deep = next(position for depth, position, _, _ in main_locals if depth == max_depth)
    code.extend([
        f'  refusal {{ depth := {max_depth - 1} }} (← load folder "nested") (.depth {first_deep})',
        f'  refusal {{ ipc.fields := {len(main_locals) - 1} }} (← load folder "nested") (.fields {main_locals[-1][1]})',
        f'  refusal {{ ipc.metadataBytes := {len(data) - 1} }} (← load folder "nested") (.envelope (.limit .metadataBytes))',
        f'  previous (← load folder "nested") {binary_at}',
    ])
    for label, data in (genuine | authored).items():
        (folder / f"{label}.arrows").write_bytes(data)
    driver = folder / "RecursiveBinarySchema.lean"
    driver.write_text("\n".join(code), encoding="utf-8")
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                    "--run", str(driver), str(folder)], cwd=ROOT, check=True)
    print(f"Checked three admitted carriers and {len(main_locals)} original fields in each nested schema, "
          f"{len(unsupported) + len(errors) + 3} typed refusals and the two previous profiles")
    return {"producer": {"cpython": platform.python_version(), "pyarrow": pa.__version__},
            "genuine_ipc": {name: fingerprint(data) for name, data in genuine.items()},
            "authored_ipc": {name: fingerprint(data) for name, data in authored.items()}}


def main():
    pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as scratch:
        assert platform.python_implementation() == "CPython"
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
