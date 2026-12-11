"""Check the printed lfp assertions from the original Set and Set_extra modules."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "lists"))
from verify import ISA_AUDIT, ISA_REV, HOL_REV, WORD_LIB, check_bundle

MODULES = "bool basic_classes function maybe num tuple list set_helpers set sorting set_extra".split()
NAMES = {
    "set": ["lfp_empty_0", "lfp_empty_1", "lfp_saturate_neg_1", "lfp_saturate_neg_2",
            "lfp_saturate_mod_3", "lfp_saturate_mod_4", "lfp_saturate_mod_5", "lfp_termination"],
    "set_extra": ["lfp_empty", "lfp_saturate_neg", "lfp_saturate_mod"],
}

# Hash the binary SHA-256 digests in order, before any changes to proof methods.
SOURCES = "32d1f9ca8bef80d55885754b2d0da10dbea24935308a4303d5aafd2c6d37fe4c"
GENERATED = {
    "isa": "4d02a28fb35e849531248895824adb5a6a5409d88c3ca4becabc16dcd46864eb",
    "hol": "a2e2a5fbb22034d6094b2db4d6676a26365a43fef32394279334092bc55b82c9",
}


def generate(src, dest, target):
    lib = src / "library"
    files = [lib / (n + ".lem") for n in MODULES]
    check_bundle(files, SOURCES)
    for module, names in NAMES.items():
        lines = (lib / (module + ".lem")).read_text()
        if re.findall(r"^assert (lfp_\w+):", lines, re.M) != names:
            raise SystemExit(f"changed source assertions in {module}")
    flags = ["-isa"] if target == "isa" else ["-hol", "-hol_remove_matches"]
    subprocess.run([src / "bin/lem", *flags, "-outdir", dest, "-wl", "ign",
                    "-wl_auto_import", "err", "-wl_rename", "err", "-auxiliary_level", "auto",
                    *(p.name for p in files)], env=dict(os.environ, LEMLIB=str(lib)), cwd=lib, check=True)
    names = MODULES + [n + "Auxiliary" for n in NAMES]
    if target == "isa":
        paths = [dest / ("Lem_" + n + ".thy") for n in names]
        support = [src / "isabelle-lib" / n for n in ("Lem.thy", "LemExtraDefs.thy")]
    else:
        paths = [dest / ("lem_" + n + "Script.sml") for n in names]
        support = [src / "hol-lib/lemScript.sml"]
    check_bundle(paths + support, GENERATED[target])
    for path in support:
        shutil.copy(path, dest)


def prepare_isabelle(dest, archive):
    if subprocess.check_output(["isabelle", "version", "-i"], text=True).strip() != ISA_REV:
        raise SystemExit("expected Isabelle2026")
    if not archive or sha256(archive.read_bytes()).hexdigest() != WORD_LIB:
        raise SystemExit("expected the Isabelle2026 Word_Lib release")
    with tarfile.open(archive) as tf:
        tf.extractall(dest.parent, filter="data")


def isabelle(dest, archive):
    prepare_isabelle(dest, archive)
    script = "theory FixedPoints imports Lem_set_extra begin\n"
    for n in range(1, 6):
        script += rf"""
lemma expand_{n}[simp]:
 "leastFixedPoint {n} f s = (if f s \<subseteq> s then s else leastFixedPoint {n-1} f (f s \<union> s))"
proof -
 have fuel: "Suc ({n-1}::nat) = {n}" by simp
 show ?thesis using leastFixedPoint.simps(2)[of "{n-1}" f s] unfolding fuel Let_def .
qed
"""
    checked = []
    for module, names in NAMES.items():
        body = (dest / f"Lem_{module}Auxiliary.thy").read_text()
        sites = re.findall(r'^lemma (lfp_\w+):\n"([^"]*)"', body, re.M)
        if [key for key, _ in sites] != names:
            raise SystemExit(f"changed Isabelle assertions in {module}")
        for key, statement in sites:
            proof = "by auto"
            if module == "set_extra":
                proof = "unfolding unbounded_lfp_def by (subst while_unfold) (auto simp: set_eq_subset)"
                if key != "lfp_empty":
                    key = "refuted_" + key
                    statement = rf"\<not> ({statement})"
            checked.append(key)
            script += f'\nlemma {key}: "{statement}"\n  {proof}\n'
    (dest / "FixedPoints.thy").write_text(script + ISA_AUDIT % " ".join(checked))
    (dest / "ROOT").write_text("""session Lem_Set_Iteration = HOL +
  sessions "HOL-Library" "HOL-Combinatorics" "Word_Lib"
  theories FixedPoints
""")
    subprocess.run(["isabelle", "build", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false",
                    "-d", dest.parent / "Word_Lib", "-D", dest], check=True)
    print("Isabelle proved 9 assertions and refuted Set_extra.lfp_saturate_neg and lfp_saturate_mod.")


def prepare_hol(dest):
    root = Path(os.environ["HOLDIR"]).resolve()
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip() != HOL_REV:
        raise SystemExit("expected the pinned HOL4 checkout")
    for n in MODULES:
        path = dest / f"lem_{n}Script.sml"
        path.write_text(path.read_text().replace(
            "Lib.with_flag (computeLib.auto_import_definitions, false)",
            "HOLFlags.with_bflags [(computeLib.auto_import_definitions, false)]"))
    includes = (HERE.parent / "numbers/Holmakefile").read_text().strip()
    (dest / "Holmakefile").write_text(includes + " $(HOLDIR)/src/real/analysis $(HOLDIR)/src/sort\n")
    return root


def hol(dest):
    root = prepare_hol(dest)
    script = (HERE / "FixedPoints.sml").read_text()
    for module, names in NAMES.items():
        body = (dest / f"lem_{module}AuxiliaryScript.sml").read_text()
        sites = re.findall(r'^val _ = lem_assertion "(lfp_\w+)" (``[^`]*``);', body, re.M)
        if [key for key, _ in sites] != names:
            raise SystemExit(f"changed HOL4 assertions in {module}")
        handler = "bounded" if module == "set" else "obstructed"
        for key, statement in sites:
            script += f'\nval _ = {handler} "{key}" {statement}\n'
    (dest / "FixedPointsScript.sml").write_text(script)
    subprocess.run([root / "bin/Holmake", "FixedPointsTheory.uo"], cwd=dest, check=True)
    log = (dest / ".hol/logs/FixedPointsTheory").read_text()
    for module, status in (("set", "PROVED"), ("set_extra", "OBSTRUCTED")):
        if re.findall(rf"^{status} (lfp_\w+)$", log, re.M) != NAMES[module]:
            raise SystemExit(f"missing HOL4 results in {module}")
    print("HOL4 proved 8 Set assertions. No relation satisfies the generated termination "
          "premises at the types of the three Set_extra assertions. Their truth is open.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lem", type=Path, help="pinned Lem checkout with bin/lem built")
    parser.add_argument("target", choices=("isa", "hol"))
    parser.add_argument("--word-lib", type=Path, help="Isabelle2026 Word_Lib archive")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp) / args.target
        dest.mkdir()
        generate(args.lem.resolve(), dest, args.target)
        if args.target == "isa":
            isabelle(dest, args.word_lib)
        else:
            hol(dest)


if __name__ == "__main__":
    main()
