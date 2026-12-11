"""Replay Set_extra ordered conversion and comparison in the pinned native kernels."""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from fixed_points import HERE, ISA_AUDIT, generate, prepare_hol, prepare_isabelle

ASSERTIONS = ["toOrderedList_0", "toOrderedList_1", "toOrderedList_2"]


def printed(path, pattern):
    sites = re.findall(pattern, path.read_text(), re.M)
    if [key for key, _ in sites] != ASSERTIONS:
        raise SystemExit("missing or changed ordered assertions")
    return sites


def isabelle(dest, archive):
    prepare_isabelle(dest, archive)
    script = (HERE / "Ordered.thy").read_text()
    sites = printed(dest / "Lem_set_extraAuxiliary.thy", r'^lemma (toOrderedList_\w+):\n"([^"]*)"')
    for key, statement in sites:
        script += f'\nlemma {key}: "{statement}"\n  by (simp add: strict_weak sorted_list_of_set_insert)\n'
    checked = ["enumerates", "infinite_choice", "same_choice", "strict_weak", "comparison", "method", "less_nonempty"]
    (dest / "Ordered.thy").write_text(script + ISA_AUDIT % " ".join(checked + ASSERTIONS))
    (dest / "ROOT").write_text("""session Lem_Ordered_Set = HOL +
  sessions "HOL-Library" "HOL-Combinatorics" "Word_Lib"
  theories Ordered
""")
    subprocess.run(["isabelle", "build", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false",
                    "-d", dest.parent / "Word_Lib", "-D", dest], check=True)
    print("Isabelle proved all three printed assertions, finite enumeration, and comparison laws.")


def hol(dest):
    root = prepare_hol(dest)
    script = (HERE / "Ordered.sml").read_text()
    sites = printed(dest / "lem_set_extraAuxiliaryScript.sml",
                    r'^val _ = lem_assertion "(toOrderedList_\w+)" (``[^`]*``);')
    for key, statement in sites:
        script += f'\nval _ = check "{key}" {statement}\n'
    (dest / "OrderedScript.sml").write_text(script)
    subprocess.run([root / "bin/Holmake", "OrderedTheory.uo"], cwd=dest, check=True)
    log = (dest / ".hol/logs/OrderedTheory").read_text()
    if re.findall(r"^PROVED (toOrderedList_\w+)$", log, re.M) != ASSERTIONS:
        raise SystemExit("missing HOL4 results")
    print("HOL4 proved all three printed assertions and the comparison laws parameterized by ARB.")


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
