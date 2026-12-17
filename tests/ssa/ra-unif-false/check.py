"""Compare RA theorem types and proof terms with Krishnaswami's 75aa5910."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TABLE = ROOT / "docs/ssa/ssa-v2/ra-unif-false-names.tsv"
SOURCE_HASH = "68641b36b130aa6f617b80858499850d5a0912c751094c9da0c2ac8a09edf2df"

# Extracted from the unsplit module under leanprover/lean4:v4.34.0.
# Each pair covers the entire type and the entire proof, in that order.
EXPECTED = {
    "SSA.RAV.sound_ra_std_unifTrue": (
        "80ca5bf4923eb9bfd6e53eb7e706d3330ed9da02bda2367c3cf3f618b4849daa",
        "35e34a55abe67a90fab4b075310528f12d9ac39876731dc22df91305cf705e41",
    ),
    "SSA.RAV.run_triple_std_unifTrue": (
        "29912d6b750f66386d5ddb16adbd2d1cffa7f73c8cf28a03657b3dd924c09f6c",
        "3100a94ef68a55af33a113c15fbc15e0f27566fa3252333d3e36822d58ad7a42",
    ),
    "SSA.RAV.run_tripleTotal_std_unifTrue": (
        "4a48a058c487b52b3f6045e38eedab254334620c3cc7ca938731f71c5971ce9b",
        "5f102f8db7980d92381a633d6ecd5e78bb563859afce9956c721782b33a60bd9",
    ),
}


def digest(tokens):
    data = json.dumps(tokens, ensure_ascii=False, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def export(project, mode, dest):
    subprocess.run(
        ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
         "--run", HERE / "Audit.lean", mode, TABLE, dest],
        cwd=project, check=True,
    )
    return {name: (ty, proof) for name, ty, proof in map(json.loads, dest.read_text().splitlines())}


def check(rows):
    if rows.keys() != EXPECTED.keys():
        raise ValueError("Unexpected declaration set")
    for name, exprs in rows.items():
        actual = tuple(map(digest, exprs))
        if actual != EXPECTED[name]:
            raise ValueError(f"Type or proof mismatch at {name}")
    print("All three types and proof terms match the pinned SHA-256 digests.")


def original_name(name):
    """Undo the versioned kernel spellings used by these three expressions."""
    std = {
        "SSA.Std.sigD16": "SSA.SC.Std.sig",
        "SSA.Std.desD16": "SSA.SC.Std.des",
        "SSA.Std.thrDesD16": "SSA.SC.Std.thrDes",
    }
    if name in std:
        return std[name]
    if name.startswith("SSA.Std."):
        return name.replace("SSA.Std.", "SSA.SC.Std.", 1)
    for tag in ("Designated", "Specified", "V029ee33c", "V75aa5910",
                "V933cfb5a", "Vc89fc0e2", "Vccc6d3b1", "Vff77e904"):
        if name.startswith(f"SSA.{tag}."):
            return name.replace(f"SSA.{tag}.", "SSA.", 1)
    return name


def translate(rows):
    used = {}

    def rename(name):
        original = original_name(name)
        if used.setdefault(original, name) != name:
            raise ValueError(f"Ambiguous translation of {original}")
        return original

    def tokens(seq):
        return ["name " + rename(t[5:]) if t.startswith("name ") else t for t in seq]

    result = {rename(n): (tokens(t), tokens(v)) for n, (t, v) in rows.items()}
    required = {
        "SSA.V029ee33c.Ref.CRule",
        "SSA.V029ee33c.Ref.CDerOn",
        "SSA.V933cfb5a.Ref.CJudg.semIn_raRunsTotCl",
        "SSA.V933cfb5a.Ref.raRunsTotClSafety",
        "SSA.V933cfb5a.Ref.raTotCl_run_tripleTotal_ra",
        "SSA.Vccc6d3b1.Ref.raRuns_run_triple_ra",
        "SSA.Vc89fc0e2.SC.Std.CDerOn.sound_std_unifTrue",
    }
    missing = required.difference(used.values())
    if missing:
        raise ValueError(f"Missing historical dependencies {sorted(missing)}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", type=Path, help="also compare with a local, built Lean source project")
    args = parser.parse_args()
    pairs = [row.split("\t") for row in TABLE.read_text().splitlines()]
    expected = {n: n.replace("SSA.", "SSA.V75aa5910.", 1) for n in EXPECTED}
    if len(pairs) != 3 or dict(pairs) != expected:
        raise ValueError("Invalid public name table")
    with tempfile.TemporaryDirectory() as tmp:
        port = translate(export(ROOT, "port", Path(tmp) / "port"))
        check(port)
        if args.reference:
            project = args.reference.resolve()
            data = (project / "SSA/RA/SoundUnifFalse.lean").read_bytes()
            if hashlib.sha256(data).hexdigest() != SOURCE_HASH:
                raise ValueError("Expected the original file at 75aa5910")
            reference = export(project, "source", Path(tmp) / "source")
            check(reference)
            if port != reference:
                raise ValueError("Compiled expression mismatch")
            print("Exact comparison with the unsplit source passed.")


if __name__ == "__main__":
    main()
