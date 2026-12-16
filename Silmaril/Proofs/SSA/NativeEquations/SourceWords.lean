module

public import Silmaril.SSA.NativeEquations.Words.Defs
public import Silmaril.SSA.LexEquations.Expression.Thms
import Silmaril.Proofs.SSA.NativeEquations.Trace

/-! # Normalization and separation in Neel Krishnaswami's intrinsic calculus -/

public section

namespace SSA.NativeEquations.Words.Proofs

variable {P E : Type} {Γ Δ : Ctx (sig P E)}

theorem calls_subst (fs : List (P ⊕ E)) (σ : Subst Γ Δ) : (calls fs).subst σ = calls fs := by
  induction fs generalizing Γ Δ with
  | nil => rfl
  | cons f fs ih => cases f <;> simp only [calls, call, Tm.subst, ih]

open LexEquations

theorem paper_visible (fs : List (P ⊕ E)) :
    ExprEq .paper (calls (Γ := Γ) fs) (calls (visible fs)) := by
  induction fs generalizing Γ with
  | nil => exact .refl _ trivial
  | cons f fs ih =>
    cases f with
    | inl p =>
      have h := ExprEq.beta (Tm.pop (S := sig P E) (Γ := Γ) p .unit)
        (ih (Γ := .unit :: Γ)).endpoints.1
      rw [Tm.subst₁, calls_subst] at h
      simpa only [calls, call, Tm.up, visible_left] using h.trans ih
    | inr e => exact .let_congr (.refl _ ⟨(by intro h; cases h), trivial⟩) ih

theorem calls_visible (fs : List (P ⊕ E)) : Eqv (calls (Γ := Γ) fs) (calls (visible fs)) :=
  (paper_visible fs).sound

private theorem normalize (fs : List (P ⊕ E)) (s : Bool) :
    Eqv (source (Γ := Γ) fs s) (source (visible fs) s) := by
  cases s
  · exact calls_visible fs
  · exact .iter_congr (calls_visible fs) (.refl _)

local notation "I" => model P E
local notation "M" => Tree.contMonad (Reply (P ⊕ E))

theorem interp_calls (fs : List (P ⊕ E)) (γ : (I).ctx Γ) :
    (I).interp (calls fs) γ = trace () false (visible fs) := by
  induction fs generalizing Γ with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | inl p =>
      change Tree.bind (Tree.bind (Tree.ret ()) (fun _ => Tree.ret ())) _ = _
      erw [Tree.ret_bind, Tree.ret_bind]
      exact ih (Γ := .unit :: Γ) (γ, ())
    | inr e =>
      change Tree.bind (Tree.bind (Tree.ret ()) (fun _ => Tree.node (Sum.inr e : P ⊕ E) Tree.ret)) _ = _
      erw [Tree.ret_bind, Tree.bind_node]
      congr 1
      funext r
      erw [Tree.ret_bind]
      exact ih (Γ := .unit :: Γ) (γ, r)

theorem interp_source (fs : List (P ⊕ E)) (s : Bool) (γ : (I).ctx Γ) :
    (I).interp (source fs s) γ = trace () s (visible fs) := by
  cases s
  · exact interp_calls fs γ
  · change Tree.bind ((I).interp (calls fs) γ)
      (fun a => (M).iter (fun p => Tree.bind (Tree.ret p.2) (fun x => Tree.ret (.inr x))) (γ, a)) = _
    rw [interp_calls]
    apply trace_bind
    simp only [Tree.ret_bind]
    exact congrFun (Continuous.repeat_bot M Prod.snd) (γ, ())

theorem source_iff {fs gs : List (P ⊕ E)} {s t : Bool} :
    Eqv (source (Γ := []) fs s) (source gs t) ↔ visible fs = visible gs ∧ s = t := by
  constructor
  · intro h
    have he := congrFun ((I).sound h) ()
    rw [interp_source, interp_source] at he
    exact trace_inj () he
  · rintro ⟨h, rfl⟩
    exact (normalize fs s).trans (h ▸ (normalize gs s).symm)

end SSA.NativeEquations.Words.Proofs
