"""Read the pinned Maybe lemma quotations in the assertion batch's native theories."""

import hashlib
import json
import re
import shutil

from check import HERE, run
from structural_native import emit, HOL_PROOFS

TEMPLATES = HERE / "emitted"
LABELS = ["isJustNothing", "fromMaybe", "maybe_map", "maybe_bind"]


def goals(src, out, target):
    # Some dependencies cannot be emitted at level 'all'. Generate just
    # Maybe and require the same primary theory up to session qualifiers.
    original = out / "original"
    original.mkdir()
    emit(src, original, "-hol" if target == "hol" else "-isa", ["maybe"], "all")
    aux = "lem_maybeAuxiliaryScript.sml" if target == "hol" else "Lem_maybeAuxiliary.thy"
    unit = aux.replace("Auxiliary", "")
    text = (original / unit).read_text()
    if target == "isabelle":
        for dep in ("bool", "basic_classes", "function"):
            text = text.replace(f'  "LEM.Lem_{dep}"\n', f'  "Lem_{dep}"\n')
    if text != (out / unit).read_text():
        raise ValueError(f"different primary theory at auxiliary level all: {unit}")

    pattern = (r'store_thm\("(\w+)",\s*(``[^`]*``)' if target == "hol"
               else r'^lemma (\w+)\s*:\s*("[^"]*")')

    def select(path):
        return [(k, p) for k, p in re.findall(pattern, path.read_text(), re.M) if k in LABELS]

    statements = select(original / aux)
    if select(out / aux) or [k for k, _ in statements] != LABELS:
        raise ValueError("unexpected Maybe schema inventory")
    print(target, aux, hashlib.sha256((original / aux).read_bytes()).hexdigest(), flush=True)
    return statements


def hol4(statements):
    return (TEMPLATES / "schema.sml").read_text() + "".join(
        f'val _ = schema "{k}" {prop} ({HOL_PROOFS.get(k, "simp []")})\n' for k, prop in statements)


def isabelle(out, statements):
    path = out / "Lem_maybeAuxiliary.thy"
    text = path.read_text().rstrip()
    if not text.endswith("\nend"):
        raise ValueError("unexpected end of Maybe theory")
    text = text[:-3] + "".join(f"lemma {k}: {prop} by auto\n" for k, prop in statements)
    path.write_text(text + "end\n")
    shutil.copyfile(TEMPLATES / "Schema.ML", out / "Schema.ML")
    return " ".join("Lem_maybeAuxiliary." + k for k, _ in statements)


def collect(out, target, rows):
    """Write only literal kernel fields. SchemaBatch proves the exact ordered equality."""
    data = ("\n".join(rows) + "\n").encode("utf-8")
    (out / "schemas").write_bytes(data)
    print(target, "polymorphic readback", hashlib.sha256(data).hexdigest(), flush=True)
    fields = [row.split(" ") for row in rows]
    path = out / "SchemaFields.lean"
    path.write_text("module\n@[expose] public def NativeFields.schemas : List (List String) := "
                    + json.dumps(fields) + "\n")
    run("lake", "env", "lean", "-DwarningAsError=true", f"--root={out}", "-o", path.with_suffix(".olean"), path)
