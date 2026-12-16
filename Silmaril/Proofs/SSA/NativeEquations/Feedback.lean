module

public import Silmaril.SSA.NativeEquations.Feedback.Defs
import Silmaril.Proofs.SSA.NativeEquations.SourceWords
import Silmaril.Proofs.SSA.NativeEquations.NativeWords

/-! # A strict square can commute even when a change of state emits a request -/

public section

namespace SSA.NativeEquations.Words.Proofs

variable {P E : Type} (fs : List (P ⊕ E))
  {L K : Ctx (sig P E)} (x : Var L .unit) (y : Var K (.sum .unit .unit))

theorem square :
    Rgn.Eqv (send y (.case step (.inl (.var .z)) (.inr (calls fs).wk₁)))
      (send y (.let_ (calls fs) step.wk₁)) := by
  apply (send_iff y).mpr
  have h := Eqv.case_beta_r_pure (S := sig P E) (Γ := [.unit]) (A := .unit)
    (.var .z) (.inl (.var .z)) (.inr (calls fs).wk₁)
  change Eqv _ (.inr ((calls fs).wk₁.subst₁ (.var .z))) at h
  rw [Tm.wk₁_subst₁_var] at h
  simpa only [Tm.up, step, Tm.wk₁, Tm.ren, Ren.lift] using h.trans (.inr_bind _)

theorem conclusion_iff :
    Rgn.Eqv (send x (source [] true)) (send x (changed fs)) ↔ visible fs = [] := by
  have hi := Eqv.let_unit (Γ := []) (calls fs)
  rw [Tm.subst₁, calls_subst] at hi
  have hc : Rgn.Eqv (send x (changed fs)) (send x (source fs true)) :=
    (send_iff x).mpr (.iter_congr hi (.refl step))
  exact ⟨fun h => ((inherited_iff x).mp (h.trans hc)).1.symm,
    fun h => ((inherited_iff (fs := []) (gs := fs) x).mpr ⟨h.symm, rfl⟩).trans hc.symm⟩

theorem pure_iff :
    (∃ v : Tm (sig P E) .pure [.unit] .unit, Eqv (calls fs) v.up) ↔ visible fs = [] := by
  let exit : Var (S := sig P E) [.unit] .unit := .z
  let packet : Var (S := sig P E) [.sum .unit .unit] (.sum .unit .unit) := .z
  constructor
  · intro hp
    exact (conclusion_iff fs exit).mp
      (inherited_uniformity exit packet .unit step step (calls fs) hp (square fs packet))
  · intro h
    exact ⟨.unit, (calls_visible fs).trans_eq (by simp only [h, calls, Tm.up])⟩

open Silmaril.Isotope Silmaril.Isotope.LetIter Silmaril.Isotope.LetIter.LocallyNameless

attribute [local instance] types effects

local notation "Γ₀" => (Silmaril.Isotope.Ctx.nil : Silmaril.Isotope.Ctx Empty (Silmaril.Ty Empty))
local notation "β₁" => (BoundCtx.nil.snoc U)

private theorem calls_rename {n m : Nat} (ρ : Fin n → Fin m) :
    LocallyNameless.Tm.rename ρ (nativeCalls fs) = nativeCalls fs := by
  induction fs generalizing n m with
  | nil => rfl
  | cons f fs ih => simp only [nativeCalls, LocallyNameless.Tm.rename, ih]

theorem native_square :
    Equiv false Γ₀ β₁ (.case nativeStep (.inl (.bv 0)) (.inr (nativeCalls fs).underBinder))
      (.let₁ (nativeCalls fs) nativeStep.underBinder) (.coprod U U) := by
  have ht := (callsTyped β₁ fs).toHasType
  have bv : HasType (P ⊕ E) Γ₀ β₁ (.bv 0) U := .bv
  have left : Equiv false Γ₀ β₁
      (.case nativeStep (.inl (.bv 0)) (.inr (nativeCalls fs).underBinder))
      (.inr (nativeCalls fs)) (.coprod U U) := by
    refine (Equiv.caseBetaR (A := U) (C := Silmaril.coprod U U) bv (.inl .bv) (.inr ht.underBinder)).trans ?_
    have h := Equiv.letBeta (pureEff := false) .bv bv
      (HasType.inr (A := U) (ht.underBinder (X := U)))
    simpa only [LocallyNameless.Tm.instantiate, LocallyNameless.Tm.bsubst,
      LocallyNameless.Tm.underBinder, calls_rename, calls_bsubst] using h
  exact left.trans ((Equiv.caseEta (.inr ht)).symm.trans (Equiv.caseBetaR (A := U) ht (.inl .bv) (.inr .bv)))

private theorem native_changed :
    Equiv false Γ₀ .nil (nativeChanged fs) (native fs true) U := by
  have hi := Equiv.letBeta (pureEff := false) .unit .unit (callsTyped β₁ fs).toHasType
  rw [LocallyNameless.Tm.instantiate, calls_bsubst] at hi
  exact .iter hi (.refl (.inr .bv))

theorem repaired_conclusion_iff :
    AbortEquiv false Γ₀ .nil (native [] true) (nativeChanged fs) U ↔ visible fs = [] := by
  have hc := native_changed fs
  exact ⟨fun h => (repaired_iff.mp (h.trans (.equiv hc))).1.symm,
    fun h => ((repaired_iff (fs := []) (gs := fs)).mpr ⟨h.symm, rfl⟩).trans (.equiv hc.symm)⟩

theorem exact_conclusion_iff :
    Equiv false Γ₀ .nil (native [] true) (nativeChanged fs) U ↔ visible fs = [] :=
  ⟨fun h => (repaired_conclusion_iff fs).mp (.equiv h),
   fun h => ((exact_iff (fs := []) (gs := fs)).mpr ⟨h.symm, rfl⟩).trans (native_changed fs).symm⟩

theorem repaired_pure_iff :
    (∃ v, Pure false v ∧ AbortEquiv false Γ₀ β₁ (nativeCalls fs) v U) ↔ visible fs = [] := by
  constructor
  · intro hp
    apply (repaired_conclusion_iff fs).mp
    exact Native.repaired_uniformity .unit (.inr .bv) (.inr .bv) hp (.equiv (native_square fs))
  · intro h
    have hv := native_visible β₁ fs
    rw [h] at hv
    exact ⟨.unit, .unit, .equiv hv⟩

theorem syntactic_iff :
    Pure false (nativeCalls (n := 1) fs) ↔ visible fs = [] := by
  constructor
  · intro h
    exact (repaired_pure_iff fs).mp ⟨_, h, .equiv (.refl (callsTyped β₁ fs).toHasType)⟩
  · suffices ∀ n, visible fs = [] → Pure false (nativeCalls (n := n) fs) from this 1
    induction fs with
    | nil => exact fun _ _ => .unit
    | cons f fs ih =>
      cases f with
      | inl p => exact fun n h => .let₁ (.op rfl .unit) (ih (n + 1) h)
      | inr e => simp only [visible_right, List.cons_ne_nil, false_implies, implies_true]

end SSA.NativeEquations.Words.Proofs
