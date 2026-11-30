"""Compare emitted native Binary streams with pinned PyArrow and original wire."""

import itertools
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
SOURCE = runpy.run_path(str(HERE.parent / "arrow-recursive-binary-stream-oracle/check.py"))
SCHEMA = SOURCE["SCHEMA"]
metadata, read_record, lean_list, field_term, EOS = (
    SOURCE[key] for key in ("metadata", "read_record", "lean_list", "field_term", "EOS")
)
HIDDEN = object()


LEAN = """
module

public meta import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Defs

open Silmaril
open Silmaril.Formats.Arrow.RecursiveSchema.Binary
open Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer

set_option maxRecDepth 8192

private meta def bytes (wire : KBytes) : ByteArray := wire.toByteArray

private meta def write (folder : System.FilePath) (name : String)
    (limits : Stream.Limits) (schema : Schema) (batches : List Observation) : IO Unit := do
  let .ok wire := emit limits schema batches |
    let .error cause := emit limits schema batches | throw (IO.userError "unexpected result")
    throw (IO.userError s!"{name} refused: {repr cause}")
  IO.FS.writeBinFile (folder / (name ++ ".arrows")) (bytes wire)

private meta def refuse (limits : Stream.Limits) (schema : Schema)
    (batches : List Observation) (wanted : Error) : IO Unit := do
  let .error cause := emit limits schema batches | throw (IO.userError "expected typed refusal")
  unless cause = wanted do throw (IO.userError s!"expected {repr wanted}, got {repr cause}")

public meta def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
"""


def bitmap(bits):
    words = bytearray((len(bits) + 7) // 8)
    for slot, bit in enumerate(bits):
        if bit:
            words[slot // 8] |= 1 << (slot % 8)
    return bytes(words)


def pack_offsets(windows):
    offsets = list(itertools.accumulate(map(len, windows), initial=0))
    assert offsets[-1] < 2**31
    return struct.pack(f"<{len(offsets)}i", *offsets)


def inspect(record, expected, fields):
    """Independently compute canonical body regions from visible logical rows."""
    nodes, buffers = iter(record.nodes), iter(record.buffers)
    end, binary_count = 0, 0

    def region(wanted):
        nonlocal end
        start, length = next(buffers)
        assert (start, length) == (end, len(wanted))
        assert record.body[start:start + length] == wanted
        end = start + length + ((-length) % 8)
        assert record.body[start + length:end] == bytes(end - start - length)

    def walk(field, cells):
        nonlocal binary_count
        valid = [cell is not None for cell in cells]
        assert next(nodes) == (len(cells), valid.count(False))
        region(bitmap(valid))
        kind = field.type
        if pa.types.is_struct(kind):
            for child in kind:
                walk(child, [cell[child.name] if cell is not HIDDEN and cell is not None else HIDDEN
                             for cell in cells])
        elif pa.types.is_list(kind):
            windows = [cell if cell is not HIDDEN and cell is not None else [] for cell in cells]
            region(pack_offsets(windows))
            walk(kind.value_field, list(itertools.chain.from_iterable(windows)))
        elif pa.types.is_binary(kind):
            windows = [cell if cell is not HIDDEN and cell is not None else b"" for cell in cells]
            region(pack_offsets(windows))
            region(b"".join(windows))
            binary_count += 1
        elif pa.types.is_boolean(kind):
            region(bitmap([cell is True for cell in cells]))
        else:
            assert kind in (pa.int32(), pa.int64())
            code = "i" if kind == pa.int32() else "q"
            words = [cell if cell is not HIDDEN and cell is not None else 0 for cell in cells]
            region(struct.pack(f"<{len(words)}{code}", *words))

    for field in fields:
        walk(field, [row[field.name] for row in expected])
    assert next(nodes, None) is None and next(buffers, None) is None and end == len(record.body)
    return binary_count


def verify(folder):
    genuine = SOURCE["produce"]()
    with pa.ipc.open_stream(genuine["nested"]) as source:
        fields = list(source.schema)
        input_batches = list(source)
    observations = [batch.to_pylist() for batch in input_batches]
    assert [batch.num_rows for batch in input_batches] == [6, 0, 4]
    fields_term = lean_list(field_term(SCHEMA["pyarrow_field"](field)) for field in fields)
    schema = f"⟨{fields_term}⟩"
    batches = lean_list(SOURCE["observation"](batch, list(range(len(fields)))) for batch in input_batches)

    binary = '⟨[.node (some "value") false .binary []]⟩'
    sample = "[⟨1, [[some (.binary [0, 1, 2, 3, 4, 5, 6, 7, 255])]]⟩]"
    code = [
        LEAN,
        f'  write folder "nested" {{ schema.ipc.batches := 3 }} {schema} {batches}',
        f'  write folder "schema_only" {{ schema.ipc.batches := 0 }} {schema} []',
        f'  write folder "exact_body_cap" {{ schema.ipc.bodyBytes := 32 }} {binary} {sample}',
        f"  refuse {{ schema.ipc.batches := 2 }} {schema} {batches} (.batchLimit 3 2)",
        f"  refuse {{ schema.ipc.bodyBytes := 16 }} {binary} {sample} (.batch 0 (.ipc (.limit .bodyBytes)))",
        f"  refuse {{ schema.ipc.rows := 0 }} {binary} {sample} (.batch 0 (.ipc (.limit .rows)))",
        f"  refuse {{ slots := 0 }} {binary} {sample} (.batch 0 (.slots 0))",
        f"  refuse {{ schema.ipc.metadataBytes := 72 }} {binary} {sample} (.schema (.metadataLimit 160))",
        f"  refuse {{}} {binary} [⟨0, []⟩, ⟨1, [[none]]⟩] (.batch 1 (.required 0 0))",
        f"  refuse {{}} {binary} [⟨1, [[some (.boolean false)]]⟩] (.batch 0 (.binaryKind 0 0))",
        f"  refuse {{}} {binary} [⟨2, [[some (.binary [])]]⟩] (.batch 0 (.rowCount 2 1))",
        '  refuse {} ⟨[.node (some "value") true .binary [.node none true .boolean []]]⟩ []'
        ' (.schema (.binaryArity 0 1))',
    ]
    driver = folder / "WriteBinary.lean"
    driver.write_text("\n".join(code) + "\n", encoding="utf-8")
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                    "--run", str(driver), str(folder)], cwd=ROOT, check=True)

    expected = {
        "nested": (fields, observations),
        "schema_only": (fields, []),
        "exact_body_cap": ([pa.field("value", pa.binary(), nullable=False)],
                           [[{"value": bytes(range(8)) + b"\xff"}]]),
    }
    published, binary_count = {}, 0
    for name, (declaration, wanted) in expected.items():
        contents = (folder / f"{name}.arrows").read_bytes()
        schema_bytes, at = metadata(contents)
        fields_wire = list(SCHEMA["original_fields"](schema_bytes, *SCHEMA["root_vector"](schema_bytes),
                                                     (4, 6, 12, 13)))
        assert [item[0] for item in fields_wire] == list(map(SCHEMA["pyarrow_field"], declaration))
        with pa.ipc.open_stream(contents) as reader:
            assert list(reader.schema) == declaration
            batches = list(reader)
        assert [batch.to_pylist() for batch in batches] == wanted
        assert [batch.num_rows for batch in batches] == list(map(len, wanted))
        for rows in wanted:
            record = read_record(contents, at)
            assert record.rows == len(rows)
            binary_count += inspect(record, rows, declaration)
            if name == "exact_body_cap":
                assert len(record.body) == 32
            at = record.end
        assert contents[at:] == EOS
        published[name] = SCHEMA["fingerprint"](contents)
    assert binary_count == 10
    print("Checked four emitted frames, ten original Binary buffer pairs, exact EOS and nine typed refusals")
    return {
        "producer": {"cpython": platform.python_version(), "pyarrow": pa.__version__},
        "input_ipc": {name: SCHEMA["fingerprint"](contents) for name, contents in genuine.items()},
        "emitted_ipc": published,
    }


def main():
    pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as scratch:
        assert platform.python_implementation() == "CPython"
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
