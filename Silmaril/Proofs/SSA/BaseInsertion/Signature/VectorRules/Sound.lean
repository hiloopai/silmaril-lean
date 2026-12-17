module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.VectorRules.Call
public import Silmaril.Proofs.SSA.BaseInsertion.Signature.VectorRules.Project
public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Inferences
public import Silmaril.SSA.BaseInsertion.Signature.Thms
public import Silmaril.SSA.BaseStructure.StepSound.Thms
public import Silmaril.SSA.RuleCorrespondence.Labels

/-! # Soundness and syntactic redirection with fresh vectors

New proofs for Neel Krishnaswami’s *ssa-v2*, §§3.10 and 4.7–4.11.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs
open Nom Ref BaseStructure FreshRefill BaseObservations
open scoped Pointwise
variable {N : Type} [DecidableEq N] [Infinite N] {j : Judg (model N) (effects N)}

theorem ofActions (h : WithActions j) : WithVectors j := by
  induction h with
  | infer hs _ ih => exact .infer hs ih
  | equation h _ _ a b => exact .equation h a b

theorem vector_sound (h : WithVectors j) : j.Valid := by
  induction h with
  | infer hs _ ih =>
    exact Step.sound (Sg := specs N) equivariant noInvent Heap.w1 Std.w2 specs_valid
      (fun _ _ _ _ h => h.elim) (step_mono ih hs)
  | equation h _ _ a b =>
    rcases h with h | h
    · exact h.valid a.typ b.typ
    · exact ⟨a.none, b.none, h.agree⟩
  | @total Γ k A n L F P ε r ha _ ih =>
    erw [lift_fixed (N := N) (Γ := Γ) n ε] at ih
    erw [new_fixed (N := N) (Γ := Γ) n ε]
    exact FreshRefill.total equivariant noInvent Heap.w1 Std.w2 _ ha ih
  | cancel ha hp _ _ a b => exact ⟨a.none, b.none, cancel _ equivariant noInvent Heap.w1 Std.w2 ha hp _ _⟩
  | replace hp hq _ hn _ _ hc a b => exact ⟨a.none, b.none, vector_agree hp hq hc hn _⟩
  | meet _ _ a b => exact RuleCorrespondence.label_meet_iff.mpr ⟨a, b⟩
  | hide _ a => exact RuleCorrespondence.label_ex_iff.mpr a

private theorem close {b} (h : Step (specs N) (effects N) WithVectors b j) : WithVectors j :=
  .infer h (fun _ d => d)

theorem vector_redirect (h : WithVectors j) (x : Var (ctx j) loc) : WithVectors (redirected j x) := by
  induction h with
  | infer hs orig ih =>
    exact close (redirect_step close (step_mono (fun i h => ⟨orig i h, ih i h⟩) hs) x)
  | equation h _ _ a b =>
    exact .equation (h.imp (fun e => heap_redirect e x) (fun e => havoc_redirect e x)) (a x) (b x)
  | @total Γ k A n L F P ε r ha _ ih =>
    simp only [ctx] at x
    simp only [redirected, redirect_generate, redirect]
    exact .total ha (ih (.s (liftVar (N := N) n x)))
  | cancel ha hp _ _ a b =>
    have h := a x
    simp only [ctx] at x
    simp only [redirected, redirect_generate, redirect, redirect_wk, redirect_lift] at h ⊢
    exact .cancel ha hp h (b x)
  | replace hp hq _ hn _ _ hc a b =>
    have h := b x
    simp only [ctx] at x
    simp only [redirected, redirect, redirect_call] at h ⊢
    exact .replace hp hq (hc x) hn (a x) h
  | meet _ _ a b => exact .meet (a x) (b x)
  | hide _ a =>
    simp only [ctx] at x
    have h := a (.s x)
    simp only [redirected, redirect_wk] at h
    exact .hide h

end SSA.BaseInsertion.Signature.Proofs
