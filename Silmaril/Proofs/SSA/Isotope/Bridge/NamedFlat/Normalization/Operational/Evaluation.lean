module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Operational.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Operational.Outcomes

/-! # Positional big-step evaluation and powerset iteration -/

public section

namespace Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat.Normalization
open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Erasure (Primitive term region)
open LambdaSSA.Semantics.Interaction (Transfer BlockInput splitTransfer)
open LambdaSSA.Semantics.Region (Eval Follow)
open Silmaril.Elgot (iter)
open Silmaril.Elgot.Nondet (Runs)

universe u v
variable {α σ : Type u} {F : Type v} {raw : Primitive (May σ) F α}
  {env : Env α} {s t : σ} {x : Value α}

theorem term_iff (a : LambdaSSA.Tm F) :
    returns (term stuck raw env a) s x t ↔ LambdaSSA.Semantics.Tm.Eval (transitions raw) env a s x t := by
  induction a generalizing env s x t with
  | var i =>
    simp only [term, returns_pure]
    exact ⟨by rintro ⟨rfl, rfl⟩; exact .var, fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  | unit =>
    simp only [term, returns_pure]
    exact ⟨by rintro ⟨rfl, rfl⟩; exact .unit, fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  | op f a ih =>
    simp only [term, returns_bind, ih]
    constructor
    · rintro ⟨_, _, ha, hf⟩; exact .op ha hf
    · intro h; cases h with | op ha hf => exact ⟨_, _, ha, hf⟩
  | let₁ a b ia ib =>
    simp only [term, returns_bind, ia, ib]
    constructor
    · rintro ⟨_, _, ha, hb⟩; exact .let₁ ha hb
    · intro h; cases h with | let₁ ha hb => exact ⟨_, _, ha, hb⟩
  | pair a b ia ib =>
    simp only [term, returns_bind, returns_pure, ia, ib]
    constructor
    · rintro ⟨_, _, ha, _, _, hb, rfl, rfl⟩; exact .pair ha hb
    · intro h; cases h with | pair ha hb => exact ⟨_, _, ha, _, _, hb, rfl, rfl⟩
  | let₂ a b ia ib =>
    simp only [term, returns_bind, ia]
    constructor
    · rintro ⟨p, _, ha, hb⟩
      cases p with
      | pair _ _ => exact .let₂ ha (ib.mp hb)
      | _ => exact False.elim hb
    · intro h; cases h with | let₂ ha hb => exact ⟨_, _, ha, ib.mpr hb⟩
  | inl a ih =>
    simp only [term, returns_bind, returns_pure, ih]
    constructor
    · rintro ⟨_, _, ha, rfl, rfl⟩; exact .inl ha
    · intro h; cases h with | inl ha => exact ⟨_, _, ha, rfl, rfl⟩
  | inr a ih =>
    simp only [term, returns_bind, returns_pure, ih]
    constructor
    · rintro ⟨_, _, ha, rfl, rfl⟩; exact .inr ha
    · intro h; cases h with | inr ha => exact ⟨_, _, ha, rfl, rfl⟩
  | case a l r ia il ir =>
    simp only [term, returns_bind, ia]
    constructor
    · rintro ⟨p, _, ha, hb⟩
      cases p with
      | inl _ => exact .case_inl ha (il.mp hb)
      | inr _ => exact .case_inr ha (ir.mp hb)
      | _ => exact False.elim hb
    · intro h; cases h with
      | case_inl ha hl => exact ⟨_, _, ha, il.mpr hl⟩
      | case_inr ha hr => exact ⟨_, _, ha, ir.mpr hr⟩
  | abort a _ =>
    simp only [term, returns_bind]
    exact ⟨fun ⟨_, _, _, h⟩ => False.elim h, fun h => by cases h⟩

variable {n : Nat} {bs : Fin n → LambdaSSA.Region F} {i j : Nat} {y : Value α}

private noncomputable def step (raw : Primitive (May σ) F α) (env : Env α)
    (bs : Fin n → LambdaSSA.Region F) (p : BlockInput α n) : May σ (Transfer α ⊕ BlockInput α n) :=
  region stuck stuck raw (extend env p.2) (bs p.1) >>= fun out => pure (splitTransfer n out)

private noncomputable def dispatch (raw : Primitive (May σ) F α) (env : Env α)
    (bs : Fin n → LambdaSSA.Region F) (p : Transfer α) : May σ (Transfer α) :=
  Sum.elim pure (iter (step raw env bs)) (splitTransfer n p)

private theorem follow_returns (h : Follow (transitions raw) env bs i x s j y t)
    (row : ∀ k {e a b z w}, Eval (transitions raw) e (bs k) a z w b →
      returns (region stuck stuck raw e (bs k)) a (z, w) b) :
    returns (dispatch raw env bs (i, x)) s (j, y) t := by
  revert row
  induction h using Follow.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | exit outside =>
    intro _
    simp only [dispatch, splitTransfer, dite_eq_right (Nat.not_lt.mpr outside), Sum.elim_inl, returns_pure, and_self]
  | step inside run _ _ ih =>
    intro row
    rw [dispatch, splitTransfer, dite_eq_left inside, Sum.elim_inr,
      congrFun (Silmaril.Elgot.LawfulElgotMonad.fixpoint _) _]
    simp only [step, bind_assoc, pure_bind, returns_bind]
    exact ⟨_, _, row _ run, ih row⟩
  | _ => trivial

private theorem runs_follow
    (row : ∀ k {e a b z w}, returns (region stuck stuck raw e (bs k)) a (z, w) b →
      Eval (transitions raw) e (bs k) a z w b)
    {p : BlockInput α n × σ} {q : Transfer α × σ}
    (h : Runs (Silmaril.Elgot.StateT.body (step raw env bs)) p q) :
    Follow (transitions raw) env bs p.1.1 p.1.2 p.2 q.1.1 q.1.2 q.2 := by
  induction h with
  | @done a b stopped =>
    obtain ⟨⟨k, v⟩, s⟩ := a
    obtain ⟨out, t⟩ := b
    obtain ⟨⟨l, w⟩, _, h, ret⟩ := returns_bind.mp (body_inl.mp stopped)
    obtain ⟨eq, rfl⟩ := returns_pure.mp ret
    unfold splitTransfer at eq
    split at eq
    · contradiction
    · cases eq
      exact .step k.isLt (row _ h) (.exit (by omega))
  | @more a a' b next _ ih =>
    obtain ⟨⟨k, v⟩, s⟩ := a
    obtain ⟨dest, t⟩ := a'
    obtain ⟨⟨l, w⟩, _, h, ret⟩ := returns_bind.mp (body_inr.mp next)
    obtain ⟨eq, rfl⟩ := returns_pure.mp ret
    unfold splitTransfer at eq
    split at eq
    · cases eq
      exact .step k.isLt (row _ h) ih
    · contradiction

private theorem returns_follow (h : returns (dispatch raw env bs (i, x)) s (j, y) t)
    (row : ∀ k {e a b z w}, returns (region stuck stuck raw e (bs k)) a (z, w) b →
      Eval (transitions raw) e (bs k) a z w b) :
    Follow (transitions raw) env bs i x s j y t := by
  unfold dispatch splitTransfer at h
  split at h
  · exact runs_follow row h
  · obtain ⟨eq, rfl⟩ := returns_pure.mp h
    cases eq
    exact .exit (by omega)

theorem region_iff (r : LambdaSSA.Region F) :
    returns (region stuck stuck raw env r) s (i, x) t ↔ Eval (transitions raw) env r s i x t := by
  induction r generalizing env s i x t with
  | br j a =>
    simp only [region, returns_bind, returns_pure, term_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, ha, ⟨rfl, rfl⟩, rfl⟩; exact .br ha
    · intro h; cases h with | br ha => exact ⟨_, _, ha, ⟨rfl, rfl⟩, rfl⟩
  | let₁ a b ib =>
    simp only [region, returns_bind, term_iff, ib]
    constructor
    · rintro ⟨_, _, ha, hb⟩; exact .let₁ ha hb
    · intro h; cases h with | let₁ ha hb => exact ⟨_, _, ha, hb⟩
  | let₂ a b ib =>
    simp only [region, returns_bind, term_iff]
    constructor
    · rintro ⟨p, _, ha, hb⟩
      cases p with
      | pair _ _ => exact .let₂ ha (ib.mp hb)
      | _ => exact False.elim hb
    · intro h; cases h with | let₂ ha hb => exact ⟨_, _, ha, ib.mpr hb⟩
  | case a l r il ir =>
    simp only [region, returns_bind, term_iff]
    constructor
    · rintro ⟨p, _, ha, hb⟩
      cases p with
      | inl _ => exact .case_inl ha (il.mp hb)
      | inr _ => exact .case_inr ha (ir.mp hb)
      | _ => exact False.elim hb
    · intro h; cases h with
      | case_inl ha hl => exact ⟨_, _, ha, il.mpr hl⟩
      | case_inr ha hr => exact ⟨_, _, ha, ir.mpr hr⟩
  | cfg e n bs ie ib =>
    change returns (region stuck stuck raw env e >>= dispatch raw env bs) s (i, x) t ↔ _
    rw [returns_bind]
    constructor
    · rintro ⟨⟨_, _⟩, _, he, tail⟩
      exact .cfg (ie.mp he) (returns_follow tail fun k => (ib k).mp)
    · intro h; cases h with
      | cfg he tail => exact ⟨_, _, ie.mpr he, follow_returns tail fun k => (ib k).mpr⟩

end Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization
