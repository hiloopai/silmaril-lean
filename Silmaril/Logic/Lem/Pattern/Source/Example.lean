module

import Silmaril.Logic.Lem.Pattern.Source.Standard
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Linked
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Direct priority at an imported public function -/

namespace Silmaril.Logic.Lem.Pattern.Source.Example
open Core Elaboration Reconstruction.Expression
open scoped Shallow

private def files := lem_files% ["f.lem" => "val pick : bool * bool -> bool
  let pick = function (true,y) -> y | (x,y) -> x end",
  "use.lem" => "import F module Alias = F"]
private def d := lem_standard% files .hol
private def w := d.development.world
private def p := d.prepared
private theorem hr : w.rules = some p.rules := d.development.files.extension.rules_eq
private theorem hd : w.types = p.types := d.development.files.extension.types_eq
private def sig : Elaboration.Signature := ⟨[], .arr (.prod .bool .bool) .bool⟩
private def view (ns : Namespace) := resolver p (.refl _) w hr hd ns sig.params

private def read? := Read.definition? d.development ["Use","Alias","pick"] sig
  (fun ns => code (R := view ns) (w.listsIncludes hr rfl)) (fun _ => strict)
  (fun ns => (standard p (.refl _) w hr hd ns sig.params p.hooks).step) 4
private def pick := read?.get (by lem_rfl)

example : pick.value.key = ["F","pick"] := by lem_rfl
example : pick.rhs.span.start.file = "f.lem" := by lem_rfl
example : Lowers w pick.ns [] [] Fin.elim0 pick.rhs.val sig.result (pick.value.saved pick.available).erase :=
  pick.result.lowers (standard_licensed p (.refl _) w hr hd pick.ns [])

local instance : TypeModel := p.types

private noncomputable def direct : Bool × Bool → Bool :=
  pick.result.tree.denote (w.runtimeAt hd) Fin.elim0 (meaningAt (view pick.ns) hd Fin.elim0) (fun i => i.elim0)

private theorem laws {u : World} {D : TypeModel} (e : u.types = D) (on : u.rules.isSome) :
    (u.runtimeAt e).reduct u.data = Data.model ∧ (u.runtimeAt e).reduct u.lists = Lists.model := by
  cases e
  exact ⟨u.dataLaw on, u.listsLaw on⟩

private theorem agrees : pick.value.apply Fin.elim0 = direct :=
  let ok := laws hd (by simp [hr])
  pick.denotes Fin.elim0 (meaningAt (view pick.ns) hd Fin.elim0)
    ok.1 ok.2
    (realizesAt (view pick.ns) hd (w.listsIncludes hr rfl) Fin.elim0)

-- Both rows accept (true,false), with different results.
example (x y : Bool) : direct (x,y) = (x && y) := by
  rw [← agrees]
  cases x <;> cases y <;> lem_rfl

end Silmaril.Logic.Lem.Pattern.Source.Example
