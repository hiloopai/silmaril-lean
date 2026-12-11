module

public import Silmaril.Logic.Lem.Recursion.Spine.Match

/-! # Ordered patterns for the curried list split -/

public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Proofs

open Core
open Silmaril.Logic.Lem.Pattern (Pat Includes Observations)

section
variable {ns ix b} (d : Split ns b ix) {e rs} (shape : b.body.val = .cases (some e) rs)
include shape

theorem scan_cons {α : Type} (test : Row → Option α)
    (miss : ∀ p, rowPattern p.val = .list [] → test (p, d.base) = none) :
    rs.findSome? test = (d.rows.map ConsArm.row).findSome? test := by
  obtain ⟨_, _, z, pre, post, tree, order, _, _, empty, _⟩ := d.shape
  have hr := (Surface.ExprNode.cases.inj (shape.symm.trans tree)).2
  rw [hr, order, List.findSome?_append, List.findSome?_append]
  simp [miss z empty]

theorem scan_nil :
    (rs.findSome? fun r => if rowPattern r.1.val matches .list [] then some r.2 else none) = some d.base := by
  obtain ⟨_, _, z, pre, post, tree, order, _, _, empty, _⟩ := d.shape
  have hr := (Surface.ExprNode.cases.inj (shape.symm.trans tree)).2
  let test := fun r : Row => if rowPattern r.1.val matches .list [] then some r.2 else none
  have hn : pre.findSome? test = none := List.findSome?_eq_none_iff.mpr (by
    intro r h
    have mem : r ∈ d.rows.map ConsArm.row := order.symm ▸ List.mem_append_left post h
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp mem
    obtain ⟨t, _, eq, _⟩ := c.shape
    simp [test, eq])
  change rs.findSome? test = _
  rw [hr, List.findSome?_append, hn]
  simp [test, empty]
end

variable {w : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding} (o : Origin w s b)
    {I : TypeModel} [Observations] (N : Model (w.frag.sum (decl o.sig.result)))
    (std : N.reduct (w.data.comp Hom.left) = Data.model)

theorem first (δ : TyEnv o.sig.params.length) (xs : List (Val δ o.elt)) :
    ∃ i, Lem.Pattern.First (l := []) (a := .list o.elt) δ (emptyEnv δ)
      xs (o.matrix N std) i (o.arms.value N δ xs) := by
  cases xs with
  | nil =>
    refine ⟨0, ?_⟩
    dsimp only [Origin.matrix, Arms.value, Term.value]
    erw [← show (o.arms.nil.map Hom.left).eval (N.sum Lem.Pattern.Primitives.model) δ (emptyEnv δ) =
      o.arms.nil.eval N δ (emptyEnv δ) from Term.eval_map ..]
    exact .hit ⟨[], ⟨rfl, rfl⟩, rfl⟩
  | cons x xs =>
    refine ⟨1, ?_⟩
    dsimp only [Origin.matrix, Arms.value]
    apply Lem.Pattern.First.skip (by rintro ⟨_, _, ⟨bad, _⟩, _⟩; cases bad)
    let σ := ((emptyEnv δ).push x).push (a := .list o.elt) xs
    erw [← show (o.arms.cons.map Hom.left).eval (N.sum Lem.Pattern.Primitives.model) δ σ =
      o.arms.cons.eval N δ σ from Term.eval_map ..]
    apply Lem.Pattern.First.hit
    exact (Pat.matches_cons ..).mpr ⟨x, xs, rfl, (emptyEnv δ).push x, rfl, rfl⟩

open Lem.Pattern (Resolver Locals First Covers)
open Lem.Pattern.Linker (Profile Denotes Aligned bodies)

private theorem match_fn {I : TypeModel} {O : @Observations I} {ps : List String}
    {F : Fragment} {M : @Model I F} {R : Resolver M ps.length} {l : Locals ps.length}
    {rows : Lem.Pattern.Expression.Rows} {a r : Ty ps.length} {u : Term F l.ctx (.arr a r)} {cs}
    (den : Denotes R l (.cases none rows) u cs) :
    ∃ arms : List (Lem.Pattern.Clause M l a r), Aligned R rows arms ∧ Covers arms ∧
      cs = bodies rows arms ∧ ∀ δ ρ x, ∃ i, First δ ρ x arms i (u.eval M δ ρ x) := by
  cases den with
  | input _ _ _ h => cases h
  | function ts clauses _ h ha hc hv =>
    cases h
    exact ⟨clauses, ha, hc, rfl, fun δ ρ x =>
      hv δ ρ (Fin.cases (motive := fun i => Val δ (ts i)) x (fun j => j.elim0))⟩

theorem head_matches {P : Profile}
    (h : Lem.Pattern.Linker.Origin P w s.visible o.sig.params [Source.name b, o.split.tl]
      ((one (.list o.elt)).push o.sig.result) (.cases none o.split.heads)
      (.arr o.elt (o.pos.stepType o.split.reuses)) o.step.erase) : o.HeadMatches P := by
  rcases h with ⟨v, e, t, cs, eq, ⟨lib, h, l, scope, den⟩, checked⟩
  let _ := v.types
  let _ : @Observations v.types := P.observations h
  obtain ⟨arms, ha, hc, rfl, hf⟩ := match_fn den
  refine ⟨v, e, lib, h, l, scope, arms, ha, hc, checked, ?_⟩
  intro δ f x xs ρ
  obtain ⟨i, hi⟩ := hf δ (scope.env δ ρ) x
  refine ⟨i, _, hi, ?_⟩
  simp only [Origin.value]
  erw [Term.erase_injective eq, scope.eval_mapped]
  rfl

end Silmaril.Logic.Lem.Recursion.Spine.Proofs
