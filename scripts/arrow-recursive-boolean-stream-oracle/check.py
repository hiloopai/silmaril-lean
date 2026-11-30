"""Check strict mixed V5 framing and positional Events against pinned PyArrow IPC."""

import json
from pathlib import Path
import runpy
import subprocess
import tempfile

import pyarrow as pa


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BATCH_DIR = HERE.parent / "arrow-recursive-boolean-batch-oracle"
BATCH = runpy.run_path(str(BATCH_DIR / "check.py"))
SIGNED = runpy.run_path(str(HERE.parent / "arrow-recursive-stream-oracle/check.py"))
metadata, read_record, lean_list, bytes_term = (BATCH[key] for key in ("metadata", "read_record", "lean_list", "bytes_term"))
fingerprint = SIGNED["fingerprint"]
EOS = SIGNED["EOS"]

LEAN = (SIGNED["LEAN"].replace("Stream.Defs", "Stream.Events.Defs")
        .replace("(Schema)", "(Field LogicalKind)")
        .replace("(wanted : Trace)", "(wanted : Trace LogicalKind)")
        .replace("readTrace limits input", "readTraceFor LogicalKind limits input")
        .replace("read limits input", "readFor LogicalKind limits input")) + """
open Silmaril.Relational
open Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events (Signature declarations eraseBatch)

private meta inductive View where
  | full | reverse | duplicates | empty

private meta def View.columns (view : View) (source : Signature LogicalKind) : Scan.Projection source :=
  match view with
  | .full => .id source
  | .reverse => .ofArray (List.finRange source.width).reverse.toArray
  | .duplicates =>
    let reverse := (List.finRange source.width).reverse
    .ofArray (reverse ++ reverse.take 1).toArray
  | .empty => .ofArray #[]

private meta def seesEvents (limits : Silmaril.Formats.Arrow.RecursiveSchema.Batch.Limits)
    (input : KBytes) (view : View) (fields : List (Option String × Field LogicalKind))
    (batches : List Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Observation)
    (terminal : Silmaril.Formats.Arrow.Events.Termination Error) : Bool :=
  match Events.readProjectedFor LogicalKind limits input view.columns with
  | .error _ => false
  | .ok ⟨source, trace⟩ =>
    declarations source == fields && trace.batches.map eraseBatch == batches &&
      trace.batches.map (·.rowCount) == batches.map (·.rowCount) && decide (trace.termination = terminal)

private meta def signedRefuses (input : KBytes) (position : Nat) : Bool :=
  match readTrace {} input with
  | .error cause => cause == .field position (.unsupported (.fieldType 6))
  | .ok _ => false

private meta def eventOpenFails (input : KBytes) : Bool :=
  match Events.readFor LogicalKind {} input with
  | .error cause => cause == .schema .expectedSchema
  | .ok _ => false
"""


def observe(source):
    opened = pa.ipc.open_stream(source)
    fields = BATCH["fields_from_original"](source, opened.schema)
    _, offset = metadata(source)
    schema_end = offset
    batches = []
    for ordinal, batch in enumerate(opened):
        record = read_record(source, offset)
        BATCH["inspect"](record, batch)
        term = f"⟨{ordinal}, {offset}, {len(record.metadata)}, {len(record.body)}, {BATCH['logical'](batch)}⟩"
        batches.append((record, batch, term))
        offset = record.end
    assert source[offset:] == EOS
    return list(opened.schema), fields, schema_end, batches, offset


def append_checks(lines, term, original, count, terminal=None, limits="{}"):
    schema, fields, schema_end, batches, ending = original
    prefix = batches[:count]
    native_end = f".eos {count} {ending}" if terminal is None else f".failed {count} {terminal[0]} ({terminal[1]})"
    event_end = ".eos" if terminal is None else f".readError (.failed {count} {terminal[0]} ({terminal[1]}))"
    declaration = lean_list(field for field, _ in fields)
    native_batches = lean_list(body for _, _, body in prefix)
    lines.append(f"#guard sees {limits} {term} ⟨⟨{declaration}⟩, {schema_end}, {native_batches}, {native_end}⟩")

    full = list(range(len(schema)))
    views = {"full": full, "reverse": full[::-1], "duplicates": full[::-1] + full[-1:], "empty": []}
    for view, indices in views.items():
        selected = lean_list(f"(some {json.dumps(schema[i].name)}, {fields[i][0]})" for i in indices)

        def projected(batch):
            if not indices:
                return f"⟨{batch.num_rows}, {lean_list('[]' for _ in range(batch.num_rows))}⟩"
            # Assemble positional PyArrow columns with unique temporary names
            # for the fixture helper that obtains logical values by name.
            columns = [batch.column(i) for i in indices]
            named = pa.RecordBatch.from_arrays(columns, names=[f"column_{i}" for i in range(len(columns))])
            return BATCH["logical"](named)

        values = lean_list(projected(batch) for _, batch, _ in prefix)
        lines.append(f"#guard seesEvents {limits} {term} .{view} {selected} {values} ({event_end})")


def verify(folder):
    pins = json.loads((BATCH_DIR / "fixtures.json").read_text(encoding="utf-8"))
    genuine = BATCH["produce"]()
    assert pa.__version__ == pins["pyarrow"]
    assert {name: fingerprint(source) for name, source in genuine.items()} == pins["genuine_ipc"]
    original = {name: observe(source) for name, source in genuine.items()}
    assert [record.rows for record, _, _ in original["mixed"][3]] == [12, 0]
    assert not original["schema_only"][3]

    first, second = [record for record, _, _ in original["late"][3]]
    edited = BATCH["BATCH"]["edit_record"](genuine["late"], second, second.node_start + 8, "q", 0)
    assert edited[:first.end] == genuine["late"][:first.end]
    assert fingerprint(edited) == pins["authored_ipc"]["late_boolean_null_count"]

    labeled = {"missingEos": genuine["mixed"][:-8], "trailingByte": genuine["mixed"] + b"\x00",
               "eosWithoutSchema": EOS}
    lines = [LEAN]
    for name, source in (genuine | labeled | {"lateNulls": edited}).items():
        term = "".join(part.title() if i else part for i, part in enumerate(name.split("_")))
        lines.append(f"private meta def {term} : KBytes := {bytes_term(source)}")

    for name, term in (("mixed", "mixed"), ("schema_only", "schemaOnly"), ("late", "late")):
        append_checks(lines, term, original[name], len(original[name][3]))
    append_checks(lines, "lateNulls", original["late"], 1,
                  (second.start, ".rows (.source (.nullCount 0 0 3))"))
    append_checks(lines, "missingEos", original["mixed"], 2,
                  (original["mixed"][4], ".envelope (.malformed .truncated)"))
    append_checks(lines, "trailingByte", original["mixed"], 2,
                  (original["mixed"][4], ".trailingBytes"))
    append_checks(lines, "schemaOnly", original["schema_only"], 0, limits=SIGNED["limit"]("batches := 0"))
    append_checks(lines, "mixed", original["mixed"], 2, limits=SIGNED["limit"]("batches := 2"))
    append_checks(lines, "mixed", original["mixed"], 1,
                  (original["mixed"][3][1][0].start, ".batchLimit"),
                  limits=SIGNED["limit"]("batches := 1"))
    lines.extend([
        "#guard openFails {} eosWithoutSchema .expectedSchema",
        "#guard eventOpenFails eosWithoutSchema",
        f"#guard signedRefuses mixed {original['mixed'][1][0][1]}",
    ])

    driver = folder / "Check.lean"
    driver.write_text("\n".join(lines) + "\n", encoding="utf-8")
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", str(driver)],
                   cwd=ROOT, check=True)
    print("Checked three genuine mixed IPC streams, four original batches, exact cursors, four views and six typed refusals")
    return {"authored_ipc": {name: fingerprint(source) for name, source in labeled.items()}}


def main():
    pins = json.loads((HERE / "fixtures.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as scratch:
        assert verify(Path(scratch)) == pins


if __name__ == "__main__":
    main()
