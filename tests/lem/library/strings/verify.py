"""Check the string library of Lem 3802cb0 with Standard or the two native provers."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
EMITTED = HERE.parents[1] / "emitted"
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
# Kernel readbacks in source order, after the three Isabelle specializations.
EXPORTS = {
    "hol": ("34c90febdd66342108e25273120dd903e08e794d0510f4a9d78cfc529c5751c6",
            "3f1251a8ae6d8940b5378917c7e06d738a1262351950ba2eee9ce2231ffaaf64"),
    "isa": ("e01ddb652322328b24af74f1afea1e406f22ad57b9eabd5401182012c9999b8a",
            "0ae0f6661a82f5c8391ed125f5708b88297c9734b4a0775799ad4976f995d2f7"),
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
    shutil.copy(EMITTED / "Readback.ML", dest)
    for n, names in labels.items():
        path = dest / ("Lem_" + n + "Auxiliary.thy")
        body = path.read_text().rstrip()
        if re.findall(r"^lemma (\w+) *:", body, re.M) != names or not body.endswith("\nend"):
            raise SystemExit(f"missing or reordered Isabelle assertions in {n}")
        body = body.removesuffix("end").replace("| normalization)", "| code_simp)")
        audit = r"""ML_file "Readback.ML"
ML \<open>
  val proofs = @{thms %s}
  fun fields th =
    let
      val name = Thm_Name.print (Thm.get_name_hint th)
      val vs = Term.add_tvars (Thm.prop_of th) []
      (* Empty lists leave the element type undetermined in exactly three theorems. *)
      val poly = member (op =) ["stringLength_0", "empty_string_0", "string_patterns_0"] (Long_Name.base_name name)
      val _ = if length vs = (if poly then 1 else 0) then () else error "unexpected type variables"
      val ground = Thm.instantiate (TVars.make (map (fn v => (v, @{ctyp char})) vs), Vars.empty) th
      val body = Readback.proposition (Thm.strip_shyps ground)
    in ["isabelle", "claim"] @ Readback.qualified name @
       Readback.typ (fastype_of body) @ Readback.expr body end
  val _ = File.write (Path.append (Resources.master_directory @{theory}) (Path.basic "%s.fields"))
    (String.concat (map (Readback.row o fields) proofs))
  fun closed th = null (Thm.hyps_of th) andalso Thm.nprems_of th = 0 andalso
    null (Term.add_frees (Thm.prop_of th) []) andalso null (Term.add_vars (Thm.prop_of th) [])
  val _ = if forall closed proofs andalso null (Thm_Deps.all_oracles proofs)
          then () else error "open assertion or oracle"
\<close>
end
""" % (" ".join(names), n)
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
        reader = (EMITTED / "observe.sml").read_text().replace('"readback"', f'"{n}.fields"')
        path.write_text(body.replace(start, start + ";\n" + reader + (HERE / "Assertions.sml").read_text())
                        + "\nval _ = TextIO.closeOut out;\n")
        roots.append(name + "Theory.uo")
    includes = (HERE.parent / "numbers/Holmakefile").read_text().strip()
    (dest / "Holmakefile").write_text(includes + " $(HOLDIR)/src/real/analysis $(HOLDIR)/src/sort\n")
    shutil.copy(HERE / "StringDisplayScript.sml", dest)
    subprocess.run([Path(os.environ["HOLDIR"]) / "bin/Holmake", *roots], cwd=dest, check=True)
    for n, names in labels.items():
        log = (dest / ".hol/logs" / ("lem_" + n + "AuxiliaryTheory")).read_text()
        if re.findall(r"^PROVED (\w+)$", log, re.M) != names:
            raise SystemExit(f"missing or reordered HOL4 proofs in {n}")


def literals(lib, isa):
    """Use unedited assertions and instances, with reduced imports."""
    def excerpt(module, *ranges):
        lines = (lib / (module + ".lem")).read_text().splitlines(keepends=True)
        return "".join(line for i, line in enumerate(lines, 1)
                       if any(a <= i <= b for a, b in ranges))

    # Keep the original offsets of all ten character/string comparisons.
    # The intervening list comparison requires the separate list instance.
    prefix = excerpt("string", (1, 38))
    omit = excerpt("string", (39, 39))
    suffix = excerpt("string", (40, 44))
    files = {
        "bool": excerpt("bool", (15, 19), (21, 23)),
        "basic_classes": excerpt("basic_classes", (5, 5), (22, 25), (55, 60), (293, 309)),
        "list": excerpt("list", (34, 34)),
        "string": prefix + " " * (len(omit.encode()) - 1) + "\n" + suffix,
    }
    inputs = ",\n".join(f'"{n}.lem" => {json.dumps(text)}' for n, text in files.items())
    yield f"def files := lem_files% [{inputs}]"
    target = ".isabelle" if isa else ".hol"
    yield f"noncomputable def linked := files.standardWith {target} (some Standard.fullPredicates) (by lem_rfl)"
    yield (f"theorem linked_ok : Standard.linkSources {target} _ (some Standard.fullPredicates) = "
           ".ok linked := files.standardWith_ok _")
    yield "noncomputable def b := (Source.standard? linked).get (by lem_rfl)"
    for byte, count in ((True, 6), (False, 4)):
        for i in range(count):
            name = f"{'char' if byte else 'string'}_simple_{i}"
            flags = f"{str(i < count - 1).lower()} {str(byte).lower()}"
            yield f"""namespace Slice_{name}
noncomputable def q := Shallow.namedClaim linked.development ["String","{name}"] (by lem_rfl)
def pair := (Literal.values? {str(isa).lower()} {flags} fields_{name}).get (by lem_rfl)
theorem shape : Source.normal b q.claim.term = Literal.form b {flags} pair.1 pair.2 := by lem_rfl
theorem checked : (Literal.verify? b q fields_{name} {flags} pair.1 pair.2 shape).isSome := by lem_rfl
theorem sentence : q.claim.obligation.sentence.holds (Development.runtime linked.development.world) :=
  Literal.sentence _ _ _ _ _ _ _ checked
end Slice_{name}"""
    yield """namespace Slice_char_simple_0
def other := fields_char_simple_0.take 4 ++ fields_char_simple_1.drop 4
theorem swapped : (Literal.verify? b q other true true pair.1 pair.2 shape).isNone := by lem_rfl
end Slice_char_simple_0"""


def kernel_rows(lib, dest, target):
    """Replay every literal export, then pair the ten scalar comparisons in a reduced link."""
    isa = "true" if target == "isa" else "false"
    script = ["""module
public import Silmaril.Logic.Lem.Library.Strings.Emitted.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Library.Numbers.Emitted.Defs
import all Silmaril.Logic.Lem.Library.Strings.Defs
import all Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Defs
import all Init.Data.Repr
import all Init.Data.String.Modify
import all Silmaril.Logic.Lem.Classes.Adapter.Defs
import all Silmaril.Logic.Lem.Directives.Linker.Declaration

open Silmaril.Logic.Lem Library.Strings.Emitted
open Standard.VerifiedTargets.Emitted (Fields read)
open scoped Shallow
set_option maxRecDepth 32768
@[expose] public section
"""]
    script.append(f"namespace StringReadback.{target}")
    for n in ("string", "string_extra"):
        for line in (dest / (n + ".fields")).read_text().splitlines():
            xs = line.split()
            name = xs[3]
            fields = f"fields_{name}"
            script.append(f"def {fields} : Fields := {json.dumps(xs)}")
            script.append(f"theorem {name} : (table {isa}).truth? model {fields} = some true := by lem_rfl")
            script.append(f"theorem range_{name} : (read (table {isa}) ({fields}.take 4) .bool {fields}).map "
                          f"(fun t => byteRange t.erase) = some true := by lem_rfl")
    script.extend(literals(lib, target == "isa"))
    script.append(f"end StringReadback.{target}")
    driver = dest / "StringReadback.lean"
    driver.write_text("\n\n".join(script) + "\n")
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                    f"--root={dest}", "-o", driver.with_suffix(".olean"), driver], check=True)
    print(f"{target}: kernel checked 42 native exports and 10 source sentences with reduced imports.")


def replay(lib, dest, target):
    from standard import build_driver
    sys.path.insert(0, str(HERE.parents[1]))
    from coverage import driver_environment

    for name, expected in zip(("string", "string_extra"), EXPORTS[target], strict=True):
        actual = sha256((dest / (name + ".fields")).read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f"unexpected {target} {name} kernel export {actual}")
    build_driver()
    kernel_rows(lib, dest, target)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                    "--run", HERE / "Logical.lean", "--sentences", target, lib, dest],
                   env=driver_environment(dest), check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lem", type=Path, help="pinned Lem tree with bin/lem built for prover tests")
    parser.add_argument("target", choices=("standard", "isa", "hol"))
    parser.add_argument("--word-lib", type=Path, help="Isabelle2026 Word_Lib tar.gz")
    parser.add_argument("--full-list", "--full-imports", action="store_true",
                        help="Standard only. Keep every display import with guarded unfoldr and an explicit HOL4 ARB.")
    parser.add_argument("--keep-readback", type=Path, metavar="DIR",
                        help="Save the two exports and checked Lean files under DIR/hol or DIR/isa.")
    parser.add_argument("--original-declarations", action="store_true",
                        help="Also kernel-check the source order and ten expression spans in the four original files.")
    args = parser.parse_args()
    if args.keep_readback and args.target == "standard":
        parser.error("--keep-readback requires hol or isa")
    if args.original_declarations and args.target == "standard":
        parser.error("--original-declarations requires hol or isa")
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
        replay(src / "library", dest, args.target)
        evidence = ["string.fields", "string_extra.fields", "StringReadback.lean"]
        if args.original_declarations:
            import declarations
            declarations.check(src / "library", dest, args.target)
            evidence.append("StringDeclarations.lean")
        if args.keep_readback:
            out = args.keep_readback / args.target
            out.mkdir(parents=True)
            for name in evidence:
                shutil.copyfile(dest / name, out / name)
        print(f"{args.target}: proved 42 closed assertions and the display and migration laws without oracles.")


if __name__ == "__main__":
    main()
