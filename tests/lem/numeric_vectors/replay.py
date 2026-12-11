"""Replay the closed Lem vector examples in pinned HOL4 and Isabelle/HOL."""

import os
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
HOL_REVISION = "b92a6db59ff2b41870fb3481adec0323bdb8803f"
ISABELLE_REVISION = "096842708b28"
GOALS = 18

HOL_CHECK = r"""open HolKernel Parse boolLib;
fun check name eqn = let
  val (lhs,rhs) = boolSyntax.dest_eq eqn
  fun norm t = Conv.REDEPTH_CONV Thm.BETA_CONV t handle UNCHANGED => Thm.REFL t
  val th = Thm.TRANS (norm lhs) (Thm.SYM (norm rhs))
  val _ = if Term.aconv (Thm.concl th) eqn andalso null (Thm.hyp th)
             andalso Tag.isEmpty (Thm.tag th) then () else raise Fail name
in print ("Proved " ^ name ^ "\n") end;
"""

ISA_CHECK = r"""ML \<open>
val proofs = @{thms %s}
val _ = if length proofs = %d andalso null (Thm_Deps.all_oracles proofs) andalso
  forall (null o Thm.hyps_of) proofs andalso forall (null o Thm.prems_of) proofs
  then () else error "unexpected oracle or hypothesis"
\<close>
end
"""


def inputs(path):
    rows = [line.split("\t") for line in path.read_text().splitlines()]
    if len(rows) != GOALS or len(dict(rows)) != GOALS:
        raise ValueError(f"Expected {GOALS} distinct checks in {path.name}")
    return dict(rows)


def emit(directory, hol, isa, session):
    sml = "".join(f'val _ = check "{k}" ``{eqn}``;\n' for k, eqn in hol.items())
    (directory / "vectors.sml").write_text(HOL_CHECK + sml)
    (directory / "ROOT").write_text(f"""session {session} = HOL +
  options [document = false, quick_and_dirty = false, skip_proofs = false]
  theories Vector_Check
""")
    body = "".join(f'lemma vr_{k}: "{eqn}" by (rule refl)\n' for k, eqn in isa.items())
    names = " ".join(f"vr_{k}" for k in isa)
    (directory / "Vector_Check.thy").write_text(
        "theory Vector_Check imports Main begin\n" + body + (ISA_CHECK % (names, GOALS))
    )


def run(cmd, directory, expect_error=None):
    result = subprocess.run(
        cmd, cwd=directory, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    )
    if expect_error is None:
        ok = result.returncode == 0
    else:
        ok = result.returncode != 0 and expect_error in result.stdout
    if not ok:
        raise RuntimeError(f"Unexpected result from {cmd[0]}\n{result.stdout}")
    return result.stdout


def check(directory, hol_root):
    subprocess.run([
        "lake", "env", "lean", "-DwarningAsError=true", "--run", HERE / "Check.lean", directory
    ], check=True)
    hol, isa = inputs(directory / "hol.tsv"), inputs(directory / "isabelle.tsv")
    if list(hol) != list(isa):
        raise ValueError("The target labels disagree")
    emit(directory, hol, isa, "LemClosedVectors")
    hol_cmd = [hol_root / "bin" / "hol", "run", "--bare", "vectors.sml"]
    isa_cmd = ["isabelle", "build", "-o", "threads=4", "-D", "."]
    proved = [s for s in run(hol_cmd, directory).splitlines() if s.startswith("Proved ")]
    if proved != ["Proved " + k for k in hol]:
        raise RuntimeError("Incomplete HOL4 replay")
    run(isa_cmd, directory)
    print(f"HOL4 and Isabelle each proved {GOALS} equations without hypotheses or oracles.")

    # An unrestricted consumer can distinguish noncanonical empty inputs.
    unnormalized = []
    for rows in (hol, isa):
        lhs, rhs = rows["normalize0"].split(" = ")
        if not lhs.endswith(" g xs") or not rhs.startswith("g ("):
            raise ValueError("Unexpected empty operand")
        unnormalized.append(dict(rows, normalize0=lhs + " = g xs"))
    emit(directory, *unnormalized, "LemClosedVectorsUnnormalized")
    errors = run(hol_cmd, directory, 'origin_function = "TRANS"')
    if "Proved pass2" not in errors or "Proved normalize0" in errors:
        raise RuntimeError("HOL4 did not stop at the unnormalized operand")
    run(isa_cmd, directory, "g xs")
    print("Both provers refused the unnormalized operand.")

    # Require a failure at the altered coordinate, after the fusion check.
    for rows in (hol, isa):
        if not rows["middle_value"].endswith(" = u4"):
            raise ValueError("Unexpected middle coordinate")
        rows["middle_value"] = rows["middle_value"].removesuffix("u4") + "u3"
    emit(directory, hol, isa, "LemClosedVectorsNegative")
    errors = run(hol_cmd, directory, 'origin_function = "TRANS"')
    if "Proved middle_fusion" not in errors or "Proved middle_value" in errors:
        raise RuntimeError("HOL4 did not stop at the altered coordinate")
    run(isa_cmd, directory, "u4 = u3")
    print("Both provers refused the preceding coordinate.")


if __name__ == "__main__":
    if not os.environ.get("HOL"):
        raise SystemExit("Set HOL to a built HOL4 checkout")
    hol_root = Path(os.environ["HOL"]).resolve()
    rev = subprocess.check_output(["git", "-C", hol_root, "rev-parse", "HEAD"], text=True)
    if rev.strip() != HOL_REVISION:
        raise SystemExit(f"Build HOL4 at {HOL_REVISION}")
    subprocess.run(["git", "-C", hol_root, "diff", "--quiet", "HEAD", "--", "src"], check=True)
    rev = subprocess.check_output(["isabelle", "version", "-i"], text=True)
    if rev.strip() != ISABELLE_REVISION:
        raise SystemExit(f"Use Isabelle2026 at {ISABELLE_REVISION}")
    subprocess.run(["lake", "build", "--wfail", "+Silmaril.Logic.Lem.Numeric.Shallow.MatrixCode",
                    "+Silmaril.Logic.Lem.Numeric.Vector.Church.Canonical.Defs"], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), hol_root)
