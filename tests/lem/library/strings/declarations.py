"""Optional kernel comparison with the four complete Lem string and display files."""

import json
import os
import subprocess


def source(lib, dest, target):
    """Use the fields already checked in StringReadback, in kernel export order."""
    isa = target == "isa"
    profile = "isabelle" if isa else "hol"
    modules = ("string", "show", "string_extra", "show_extra")
    files = ",\n".join(f'  "{n}.lem" => {json.dumps((lib / (n + ".lem")).read_bytes().decode())}'
                       for n in modules)
    yield f"""module

public import StringReadback
import all StringReadback
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! Literal texts from rems-project/lem 3802cb04. See NOTICES/Lem/LICENSE. -/

open Silmaril.Logic.Lem Elaboration Library.Strings.Emitted
open Standard.VerifiedTargets.Emitted (Fields)
open scoped Shallow
set_option maxRecDepth 65536
@[expose] public section
namespace StringReadback.{target}.Original

def inputs := lem_files% [
{files}]

def label (d : Surface.Decl) : Option String :=
  match d.val with
  | .claim kind ts n _ => if selected .{profile} (claimTargets kind ts) then some n.val else none
  | _ => none

def labels (f : Surface.File) := (moduleName f, f.decls.filterMap label)
def flat (d : Surface.Decl) := match d.val with | .moduleDef .. => false | _ => true

theorem top_level : inputs.val.all (fun f => f.decls.all flat) = true := by lem_rfl"""
    for module, count in (("string", 28), ("string_extra", 14)):
        names = [row.split()[3] for row in (dest / (module + ".fields")).read_text().splitlines()]
        refs = ",\n".join("  fields_" + name for name in names)
        header = [profile, "claim", ("Lem_" if isa else "lem_") + module + "Auxiliary"]
        yield f"""def {module}Rows : List Fields := [
{refs}]

theorem {module}_headers :
    {module}Rows.map (·.take 3) = List.replicate {count} {json.dumps(header)} := by lem_rfl"""

    yield """theorem source_order : inputs.val.map labels =
    [(some "String", stringRows.map fun r => r[3]!), (some "Show", []),
      (some "String_extra", string_extraRows.map fun r => r[3]!), (some "Show_extra", [])] := by lem_rfl

def literals (fs : List Surface.File) : List Surface.Decl :=
  fs.flatMap fun f => if f.filename == "string.lem" then f.decls.filter fun d =>
    let n := d.span.start.line
    (33 ≤ n && n ≤ 38) || (41 ≤ n && n ≤ 44)
  else []

theorem unchanged : literals inputs.val = literals files.val := by lem_rfl

abbrev Info := Key × Surface.ClaimKind × Surface.Expr

def original (d : Surface.Decl) : Option Info :=
  match d.val with
  | .claim kind _ n e => some (["String", n.val], kind, e)
  | _ => none

def named {k} (q : Shallow.NamedClaim linked.development k) : Option Info :=
  some (k, q.claim.kind, q.claim.source)

def Paired (src : Option Info) (xs : Fields) : Prop :=
  ∃ k, ∃ o : Observation linked.development b k xs,
    let q := o.named.claim.obligation
    named o.named = src ∧ eval o.term = true ∧
      q.sentence.holds (Development.runtime linked.development.world) ∧
      q.body.sentence.holds (Development.runtime q.origin)

theorem paired {k} {q : Shallow.NamedClaim linked.development k} {xs neg byte x y e}
    (ok : (Literal.verify? b q xs neg byte x y e).isSome) : Paired (named q) xs := by
  obtain ⟨o,h,yes⟩ := (Literal.verify? b q xs neg byte x y e).get ok
  have holds := o.sentence_iff.mp yes
  exact ⟨k,o,congrArg named h,yes,holds,(Development.obligation_origin _).mp holds⟩"""

    # Index 6 is the list comparison. Its dictionary uses listEqualBy.
    slices = [f"Slice_{kind}_simple_{i}" for kind, n in (("char", 6), ("string", 4)) for i in range(n)]
    claims = ",\n".join(f"    named {sl}.q" for sl in slices)
    proofs = "\n".join(f"  refine .cons (paired {sl}.checked) ?_" for sl in slices)
    yield f"""theorem actual_claims : (literals inputs.val).map original = [
{claims}] := by
  rw [unchanged]
  lem_rfl

theorem linked_literals : List.Forall₂ Paired ((literals inputs.val).map original)
    (stringRows.take 6 ++ (stringRows.drop 7).take 4) := by
  rw [actual_claims]
{proofs}
  exact .nil

run_elab do
  for n in [``string_headers,``string_extra_headers,``top_level,``source_order,``unchanged,
      ``actual_claims,``linked_literals] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{{n}} depends on {{ax}}"

end StringReadback.{target}.Original"""


def check(lib, dest, target):
    driver = dest / "StringDeclarations.lean"
    driver.write_text("\n\n".join(source(lib, dest, target)) + "\n")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, [str(dest), os.getenv("LEAN_PATH")])))
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                    f"--root={dest}", driver], env=env, check=True)
    print(f"{target}: kernel matched the original declaration order and paired 10 unchanged expressions.")
