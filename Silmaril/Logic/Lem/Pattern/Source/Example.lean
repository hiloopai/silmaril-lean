module

import Silmaril.Logic.Lem.Pattern.Source.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A first-hit equation for an actual saved definition -/

namespace Silmaril.Logic.Lem.Pattern.Source.Example
open Core Elaboration Reconstruction.Expression
open scoped Shallow

private def files := lem_files% ["f.lem" => "val pick : bool * bool -> bool
  let pick = function (true,y) -> y | (x,y) -> x end"]
private def d := lem_standard% files .hol
private def w := d.development.world
private def p := d.prepared
private theorem hr : w.rules = some p.rules := d.development.files.extension.rules_eq
private theorem hd : w.types = p.types := d.development.files.extension.types_eq
private def key := ["F", "pick"]
private def source? := d.development.files.jobs.findSome? fun
  | .definition k ns _ rhs => if k = key then some (ns,rhs) else none
  | _ => none
private def original := source?.get (by lem_rfl)
private def saved := (w.bodyAt key).get (by lem_rfl)
private def sig : Scheme := ⟨0, .arr (.prod .bool .bool) .bool⟩
private def term : Body w.frag sig := (show saved.scheme = sig by lem_rfl) ▸ saved.term

private def reader := standard p (.refl _) w hr hd original.1 [] p.hooks
private def read? := Read.read w original.1 _ _ reader.step 4 [] Fin.elim0 original.2.val term
private def result := read?.get (by lem_rfl)

example : Lowers w original.1 [] [] Fin.elim0 original.2.val sig.body term.erase :=
  result.lowers (standard_licensed p (.refl _) w hr hd original.1 [])

local instance : TypeModel := w.types
private def res := resolver p (.refl _) w hr hd original.1 []

private noncomputable def direct : Bool × Bool → Bool :=
  result.tree.denote w.runtime Fin.elim0 (meaning (ps := []) (R := res) Fin.elim0) (fun i => i.elim0)

private theorem agrees : term.value w.runtime Fin.elim0 = direct :=
  congrFun (result.eval (δ := Fin.elim0) (w.dataLaw (by simp [hr])) (w.listsLaw (by simp [hr]))
    (realizes (ps := []) (R := res) (w.listsIncludes hr rfl) Fin.elim0)) (fun i => i.elim0)

-- Both rows accept (true,false), with different results.
example (x y : Bool) : direct (x,y) = (x && y) := by
  rw [← agrees]
  cases x <;> cases y <;> lem_rfl

end Silmaril.Logic.Lem.Pattern.Source.Example
