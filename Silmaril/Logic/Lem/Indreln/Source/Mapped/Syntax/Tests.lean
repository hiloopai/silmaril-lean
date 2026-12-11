module

import all Silmaril.Logic.Lem.Shallow.Notation
import Silmaril.Logic.Lem.Pattern.Linker.Defs
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import Silmaril.Logic.Lem.Indreln.Source.Mapped.Syntax.Thms
meta import Lean.Util.CollectAxioms

/-! # The original JTidxsub callback at any nominal carrier -/

namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Tests
open Core Reconstruction.Expression
open scoped Shallow

-- caml_typedef.lem:1969,1975. Only this expression is under test.
private def files := lem_files% ["callback.lem" => "
assert rows :
((List.all (fun b -> b) ((List.map (fun (t_',t_'') -> JTidxsub (t_list) t_' t_'') t'_t''_list))))
"]

private def written : Option Surface.Expr := do
  let [f] := files.val | none
  let [⟨_, .claim _ _ _ e⟩] := f.decls | none
  return e

private def e := written.get (by lem_rfl)
private abbrev ty : Ty 0 := Adapter.named ["Caml_typedef"] "typexpr"
private abbrev sig : Signature 0 1 := fun _ => ⟨3, Fin.cases (.list ty) (fun _ => ty)⟩
private abbrev ls := ["t'_t''_list", "t_list"]
private abbrev ctx : Ctx 0 2 := (Ctx.push Fin.elim0 (.list ty)).push (.list (.prod ty ty))

variable (t : Surface.Target) (D : TypeModel)

private def w := Elaboration.World.start (Pattern.Linker.rules t D) D
private abbrev A := @Val 0 D Fin.elim0 ty
private def c : Context (w t D) [] sig :=
  { visible := .mk [] [] [], names := fun _ => "JTidxsub", blocked := [], noModes := true }
private def go : Reader (w t D) (c t D).visible := fun ps ns Γ x hint =>
  Elaboration.synthGroup (w t D) ((Pattern.Linker.adapter t D).hooks.runGroup (w t D) rfl rfl)
    (c t D).visible ps 32 ns Γ (fun _ => none) x hint none

private def result := (readEach (c t D) (go t D) ls ctx e).toOption.join
private def u := (result t D).get (by lem_rfl)

private def env (ts : List (A D)) (rows : List (A D × A D)) : @Env 0 2 (w t D).types Fin.elim0 ctx :=
  Fin.cases rows (Fin.cases ts fun i => i.elim0)

private def obs (f : Fact (w t D).types sig Fin.elim0) : List (A D) × A D × A D :=
  (f.2 0, f.2 1, f.2 2)

private theorem allRows (ts : List (A D)) (xs : List (A D × A D)) {h : Meaning (c t D)}
    (law : Laws (c := c t D) h) (a : (u t D).Reading) :
    (a.facts h (env t D ts xs)).map (obs t D) = xs.map (fun row => (ts, row)) := by
  let _ := (w t D).types
  rw [a.facts_eq law]
  have elem : Val Fin.elim0 (u t D).elem = (A D × A D) := by lem_rfl
  have demands : (Body.each (u t D)).demands (env t D ts xs) =
      xs.map (fun y => (u t D).fact (env t D ts xs) (cast elem.symm y)) := by lem_rfl
  rw [demands, List.map_map]
  apply List.map_congr_left
  rintro ⟨x, y⟩ _
  lem_rfl

/-- Use the checked operand trees and the actual installed pattern semantics. -/
private theorem checked (ts : List (A D)) (xs : List (A D × A D)) :
    ((u t D).read.facts (runtimeMeaning (c t D)) (env t D ts xs)).map (obs t D) =
      xs.map (fun row => (ts, row)) := by
  let _ := (w t D).types
  exact allRows t D ts xs ⟨(w t D).dataLaw rfl, (w t D).listsLaw rfl, Installed.realizes _ _⟩ _

run_elab do
  for n in [``checked, ``Body.tree_holds, ``Represents.predicate_derives, ``Group.certificate_iff, ``Represents.checker_derives] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Tests
