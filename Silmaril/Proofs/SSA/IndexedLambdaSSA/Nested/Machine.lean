module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Execution

/-! # From greatest-fixed-point divergence to a productive machine run -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA.Nested
open LambdaSSA.Resumption
open LambdaSSA.Semantics (Config Diverges)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w}
  {I : Φ → Value α → σ → Value α → σ → Prop} {a b : Control α Φ} {s t : σ}

theorem unfold_run (h : Forever I a s) : ∃ b t, Step I a s b t ∧ Forever I b t := by
  obtain ⟨c, m, rfl, rfl, step⟩ := h
  exact ⟨_, _, step 0, fun i => c (i + 1), fun i => m (i + 1), rfl, rfl, fun i => step (i + 1)⟩

theorem prepend_step (h : Step I a s b t) (g : Forever I b t) : Forever I a s := by
  obtain ⟨c, m, rfl, rfl, k⟩ := g
  refine ⟨fun i => Nat.casesOn i a c, fun i => Nat.casesOn i s m, rfl, rfl, ?_⟩
  intro i; cases i with
  | zero => exact h
  | succ j => exact k j

theorem prepend_run (h : Run I a s b t) (g : Forever I b t) : Forever I a s := by
  induction h with
  | refl => exact g
  | head h _ ih => exact prepend_step h (ih g)

/-- A positive segment may skip a whole operand or a returning child.
Saturating by finite prefixes gives a one-step coinduction. -/
theorem segments (R : Control α Φ → σ → Prop) (init : R a s)
    (advance : ∀ x m, R x m → ∃ y t z u, Step I x m y t ∧ Run I y t z u ∧ R z u) :
    Forever I a s := by
  let P := fun x m => ∃ y t, Run I x m y t ∧ R y t
  let A := {p : Control α Φ × σ // P p.1 p.2}
  have next : ∀ x : A, ∃ y : A, Step I x.val.1 x.val.2 y.val.1 y.val.2 := by
    rintro ⟨⟨x, m⟩, y, t, h, r⟩
    cases h with
    | refl =>
      obtain ⟨v, s, z, u, step, run, hz⟩ := advance _ _ r
      exact ⟨⟨(v, s), z, u, run, hz⟩, step⟩
    | head step run => exact ⟨⟨(_, _), _, _, run, r⟩, step⟩
  let path : Nat → A := Nat.rec ⟨(a, s), a, s, .refl, init⟩ (fun _ x => (next x).choose)
  exact ⟨fun i => (path i).val.1, fun i => (path i).val.2, rfl, rfl, fun i => (next (path i)).choose_spec⟩

private def atControl (I : Φ → Value α → σ → Value α → σ → Prop) : Control α Φ → σ → Prop
  | .region env r _, s => Diverges I (.region env r s)
  | .branch i v (.cfg env _ rs _), s => Diverges I (.follow env rs i v s)
  | _, _ => False

theorem to_machine {env : LambdaSSA.Semantics.Env α} {r : LambdaSSA.Region Φ}
    (h : Diverges I (.region env r s)) : Forever I (startRegion env r) s := by
  refine segments (atControl I) h ?_
  intro x m hx
  cases x with
  | term | value | request => exact hx.elim
  | region env r k =>
    cases Diverges.unfold hx with
    | let₁ a rest =>
      exact ⟨_, _, _, _, .admin .regionLet₁, (term_eval_run a _).trans (.single (.admin .regionBind₁)), rest⟩
    | let₂ a rest =>
      exact ⟨_, _, _, _, .admin .regionLet₂, (term_eval_run a _).trans (.single (.admin .regionBind₂)), rest⟩
    | case_inl a rest =>
      exact ⟨_, _, _, _, .admin .regionCase, (term_eval_run a _).trans (.single (.admin .regionLeft)), rest⟩
    | case_inr a rest =>
      exact ⟨_, _, _, _, .admin .regionCase, (term_eval_run a _).trans (.single (.admin .regionRight)), rest⟩
    | cfg_entry rest => exact ⟨_, _, _, _, .admin .cfg, .refl, rest⟩
    | cfg_follow a rest => exact ⟨_, _, _, _, .admin .cfg, region_eval_run a _, rest⟩
  | branch i v k =>
    cases k with
    | halt => exact hx.elim
    | cfg =>
      cases Diverges.unfold hx with
      | follow_body hi rest => exact ⟨_, _, _, _, .admin (.follow hi), .refl, rest⟩
      | follow_next hi a rest => exact ⟨_, _, _, _, .admin (.follow hi), region_eval_run a _, rest⟩

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested
