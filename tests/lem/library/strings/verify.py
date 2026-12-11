"""Check the string library of Lem 3802cb0 with Standard or the two native provers."""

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
sys.path.insert(0, str(HERE.parent / "numbers"))
from replay import check_bundle, WORD_LIB

# Complete import closures of Show_extra and Num_extra. The hashes cover the inputs before
# any change to a proof method or to the HOL4 dynamic flag API.
MODULES = ("bool basic_classes function maybe num tuple list string assert_extra list_extra "
           "set_helpers set sorting relation show string_extra set_extra show_extra num_extra").split()
SOURCES = "5392768426e7bef0923da9f0b979ce6d7c03e96f17a2149d188337bbb89f717b"
GENERATED = {
    "isa": "28a887eacb8420603aecae0bd3fadb1fc1de6b3453d879407dcf845a1f0c0ef6",
    "hol": "6805cc304f62b8edb9f0f9e5033067144f63d16d64c1828a7284212fbadf8814",
}
MIGRATION = {
    "isa": "cbebfee0ebaec5e5d256c2cae398b85e97fff11873cbc07a1e68185efc0e8df8",
    "hol": "770a6176fb554969e0eb10c3dcaf722aa23df7b6a022009bc42f1bcaacd14f9e",
}


def check_formatters(printed):
    """Compare both inferred signatures with the ones required by Logical.lean."""
    match = re.search(r"^module Show_extra = struct\n(.*?)^end$", printed, re.M | re.S)
    if not match:
        raise SystemExit("missing Show_extra in the compiler environment")
    for name, scheme in [
        ("stringFromSet", "forall 'a. (Basic_classes.SetType 'a) => ('a -> string) -> (set 'a) -> string"),
        ("stringFromRelation", "forall 'a. (Basic_classes.Eq 'a) (Basic_classes.SetType 'a) => "
                               "(('a * 'a) -> string) -> (set ('a * 'a)) -> string"),
    ]:
        values = re.findall(rf"^  val {name} : (.*(?:\n    .*)*)", match[1], re.M)
        if [" ".join(v.split()) for v in values] != [scheme]:
            raise SystemExit(f"unexpected compiler signature of Show_extra.{name}")


def generate(src, dest, target):
    from standard import migration as migration_sources, usable_migration

    lib = src / "library"
    flags = ["-hol", "-hol_remove_matches"] if target == "hol" else ["-isa"]
    env = dict(os.environ, LEMLIB=str(lib))
    cmd = [src / "bin/lem", *flags, "-outdir", dest, "-wl", "ign"]
    migration = subprocess.run([*cmd, "transform.lem"], cwd=lib, env=env, capture_output=True)
    if not migration.returncode or b"unbound variable: find_non_pure" not in migration.stderr:
        raise SystemExit("unexpected result for upstream Transform.List.find")
    # Replay both unedited blocks around that one declaration, with the
    # real imported library. This is a compiler check, not a prover run.
    lines = (lib / "transform.lem").read_bytes().splitlines(keepends=True)
    cut = dest / "migration"
    cut.mkdir()
    (cut / "transform.lem").write_bytes(b"".join(usable_migration(lines)))
    subprocess.run([src / "bin/lem", *flags, "-wl", "ign", "transform.lem"],
                   cwd=cut, env=env, check=True)
    print("Pinned Lem rejects transform.lem:213 (unbound find_non_pure). Both remaining blocks accepted.")
    printed = subprocess.check_output([*cmd, "-wl_auto_import", "err", "-wl_rename", "err",
                                       "-auxiliary_level", "auto", "-print_env",
                                       *(n + ".lem" for n in MODULES)], cwd=lib, env=env, text=True)
    check_formatters(printed)
    labels = {}
    for n, count in [("string", 28), ("string_extra", 14)]:
        labels[n] = re.findall(r"^assert\s+(\w+)\s*:", (lib / (n + ".lem")).read_text(), re.M)
        if len(labels[n]) != count or len(set(labels[n])) != count:
            raise SystemExit(f"unexpected unconditional source assertions in {n}")
    names = MODULES + [n + "Auxiliary" for n in labels]
    if target == "isa":
        paths = [dest / ("Lem_" + n + ".thy") for n in names]
        support = [src / "isabelle-lib" / n for n in ("Lem.thy", "LemExtraDefs.thy")]
    else:
        paths = [dest / ("lem_" + n + "Script.sml") for n in names]
        support = [src / "hol-lib/lemScript.sml"]
    check_bundle(paths + support, GENERATED[target])
    for path in support:
        shutil.copy(path, dest)
    # Generate just the client and its two facades. Keeping the imported
    # files local selects the very same theory names as the run above.
    # Generating everything together changes Lem's match compilation in
    # several unrelated theories because Transform adds option patterns.
    fixture = dest / "client"
    fixture.mkdir()
    for n in MODULES + ["map"]:
        shutil.copy(lib / (n + ".lem"), fixture)
    subprocess.run([*cmd, "-wl_rename", "err", "map.lem"], cwd=fixture, env=env, check=True)
    batch = migration_sources(lib, collections=True)
    for name, text in batch:
        (fixture / name).write_text(text)
    subprocess.run([*cmd, "-wl_rename", "err", *(name for name, _ in batch)],
                   cwd=fixture, env=env, check=True)
    names = ("lem_map", "lem_pervasives_extra", "pervasives_extra", "migration_client", "collections_client")
    paths = [dest / (n.capitalize() + ".thy" if target == "isa" else n + "Script.sml")
             for n in names]
    check_bundle(paths, MIGRATION[target])
    return labels


def isabelle(dest, labels, archive):
    if not archive or sha256(archive.read_bytes()).hexdigest() != WORD_LIB:
        raise SystemExit("supply the Isabelle2026 Word_Lib release via --word-lib")
    if subprocess.check_output(["isabelle", "version"], text=True).strip() != "Isabelle2026":
        raise SystemExit("expected Isabelle2026")
    with tarfile.open(archive) as tf:
        tf.extractall(dest.parent, filter="data")
    for n, names in labels.items():
        path = dest / ("Lem_" + n + "Auxiliary.thy")
        body = path.read_text().rstrip()
        if re.findall(r"^lemma (\w+) *:", body, re.M) != names or not body.endswith("\nend"):
            raise SystemExit(f"missing or reordered Isabelle assertions in {n}")
        body = body.removesuffix("end").replace("| normalization)", "| code_simp)")
        audit = r"""ML \<open>
  val proofs = @{thms %s}
  fun closed th = null (Thm.hyps_of th) andalso Thm.nprems_of th = 0 andalso
    null (Term.add_frees (Thm.prop_of th) []) andalso null (Term.add_vars (Thm.prop_of th) [])
  val _ = if forall closed proofs andalso null (Thm_Deps.all_oracles proofs)
          then () else error "open assertion or oracle"
\<close>
end
""" % " ".join(names)
        path.write_text(body + audit)
    shutil.copy(HERE.parent / "numbers/NumberLaws.thy", dest)
    shutil.copy(HERE / "String_Display.thy", dest)
    (dest / "ROOT").write_text("""session Lem_String_Assertions = HOL +
  sessions "HOL-Library" "HOL-Combinatorics" "Word_Lib"
  theories String_Display
""")
    subprocess.run(["isabelle", "build", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false",
                    "-d", dest.parent / "Word_Lib", "-D", dest], check=True)


def hol(dest, labels):
    for n in MODULES + ["map"]:
        path = dest / ("lem_" + n + "Script.sml")
        path.write_text(path.read_text().replace(
            "Lib.with_flag (computeLib.auto_import_definitions, false)",
            "HOLFlags.with_bflags [(computeLib.auto_import_definitions, false)]"))
    roots = ["StringDisplayTheory.uo"]
    for n in labels:
        name = "lem_" + n + "Auxiliary"
        path = dest / (name + "Script.sml")
        body = path.read_text().replace("open lemLib;", "open lemTheory;")
        start = f'val _ = new_theory "{name}"'
        path.write_text(body.replace(start, start + ";\n" + (HERE / "Assertions.sml").read_text()))
        roots.append(name + "Theory.uo")
    includes = (HERE.parent / "numbers/Holmakefile").read_text().strip()
    (dest / "Holmakefile").write_text(includes + " $(HOLDIR)/src/real/analysis $(HOLDIR)/src/sort\n")
    shutil.copy(HERE / "StringDisplayScript.sml", dest)
    subprocess.run([Path(os.environ["HOLDIR"]) / "bin/Holmake", *roots], cwd=dest, check=True)
    for n, names in labels.items():
        log = (dest / ".hol/logs" / ("lem_" + n + "AuxiliaryTheory")).read_text()
        if re.findall(r"^PROVED (\w+)$", log, re.M) != names:
            raise SystemExit(f"missing or reordered HOL4 proofs in {n}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lem", type=Path, help="pinned Lem tree with bin/lem built for prover tests")
    parser.add_argument("target", choices=("standard", "isa", "hol"))
    parser.add_argument("--word-lib", type=Path, help="Isabelle2026 Word_Lib tar.gz")
    parser.add_argument("--full-list", "--full-imports", action="store_true",
                        help="Standard only. Keep every display import with guarded unfoldr and an explicit HOL4 ARB.")
    args = parser.parse_args()
    if args.full_list and args.target != "standard":
        parser.error("--full-list requires the standard selection")
    src = args.lem.resolve()
    check_bundle(sorted((src / "library").glob("*.lem")), SOURCES)
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp) / args.target
        dest.mkdir()
        if args.target == "standard":
            from standard import verify
            verify(src / "library", dest, args.full_list)
            return
        labels = generate(src, dest, args.target)
        if args.target == "isa":
            isabelle(dest, labels, args.word_lib)
        else:
            hol(dest, labels)
        print(f"{args.target}: proved 42 closed assertions and the display and migration laws without oracles.")


if __name__ == "__main__":
    main()
