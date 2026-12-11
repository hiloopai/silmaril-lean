module

import all Silmaril.Logic.Lem.Standard.Denotation.Recursive
import all Silmaril.Logic.Lem.Development.Examples.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # A frozen recursive reference fails when its imported function changes -/

namespace Silmaril.Logic.Lem.Standard.Denotation.RecursiveTests
open Core Elaboration Development Recursion.Source
open Development.Examples.Open (imports imported table)
open scoped Shallow
set_option maxRecDepth 60000

private def files := lem_files% ["client.lem" => "import A
val scan : list bool -> bool
let rec scan [] = A.input false
    and scan (x :: xs) = scan xs"]

private def job? : Option (Scope × Surface.Decl) := do
  let [f] := files.val | none
  let env := Namespace.table ["A"] [("input", ["A", "input"])] [] {}
  let scope := fileScope [("A", {exports := env, requires := []})] imports f "Client"
  let lay ← (layoutWith (hooks .hol .unit).plan .hol (origin f) 100 scope f.decls).toOption
  let [.install ns decl _] := lay.val.2 | none
  return (ns, decl)

private def job := job?.get (by lem_rfl)
private def chosen := (check imports job.1 .hol 100 job.2).toOption.get (by lem_rfl)
private def q := chosen.accepted
private def old (b : Bool) : Interpretation imports.frag := join (runtime Development.Examples.Open.base) (table b)
private theorem allowed (b : Bool) : old b ∈ imported.admitted :=
  Development.Examples.Open.imported_models.symm ▸ Set.mem_range_self b

private def step := Extension.install imports q.primitives (by rfl)

private theorem frozen (b : Bool) :
    join (old b) q.primitives.implementation ∈ (follow freshReference step imported).admitted := by
  change _ ∈ (imported.extend Hom.left (freshReference q.primitives)).admitted
  erw [Contract.admitted_extend]
  exact ⟨allowed b, ⟨rfl, q.primitives.correct.symm⟩, fun _ h => h.elim⟩

private def ix : Fin q.header.names.length := ⟨0, by decide +kernel⟩
private abbrev Scan := List Bool → Bool
private def run {F : Fragment} {s : Scheme} (M : @Model imports.types F) (c : F.Const s)
    (δ : TyEnv s.arity) (h : @Val _ imports.types δ s.body = Scan) : Bool :=
  cast h (M s c δ) [false, true]

private def observes (M : @Model imports.types q.header.sig.fragment) :=
  run M (.fn ix) Fin.elim0 (by lem_rfl)

attribute [local irreducible] q chosen
private theorem first : observes q.primitives.implementation = true := by lem_rfl
private theorem second :
    observes (@Recursion.Signature.model imports.types _ _ q.header.sig (q.eval (I := imports.types) (old false).terms)) = false := by lem_rfl

private theorem fails : ¬ solutions q.group (old false) q.primitives.implementation := by
  intro eq
  have same := congrArg observes ((recursive_table q _ _).mp eq)
  exact Bool.false_ne_true (second.symm.trans (same.symm.trans first))

run_elab do
  for name in [``recursive_table, ``Cut.recursive_iff, ``recursive_source, ``frozen, ``first,
      ``second, ``fails] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Standard.Denotation.RecursiveTests
