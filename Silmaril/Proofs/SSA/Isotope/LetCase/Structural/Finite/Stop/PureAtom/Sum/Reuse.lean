module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional

/-! # A case on a sum slot is remembered inside its branches

Inside the left branch of `case y l r`, the slot `y` natively equals `inl` of
the branch payload, and dually on the right. Hence a later case on the same
slot reduces: a repeated query has the same answer. The equations used
call no primitive.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumProofs

open LocallyNameless (Equiv HasType Pure Tm TypedSubst)
open Reply (Γ₀ specialize)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat} {Δ : BoundCtx (Ty α) n}
set_option backward.isDefEq.respectTransparency false

theorem knownInl_typed {A B : Ty α} :
    TypedSubst (Φ := Φ) (Γ := Γ₀) ((Δ.snoc (.coprod A B)).snoc A) ((Δ.snoc (.coprod A B)).snoc A)
      knownInl :=
  Fin.cases .bv (Fin.cases (.inl .bv) (fun _ => .bv))

theorem knownInr_typed {A B : Ty α} :
    TypedSubst (Φ := Φ) (Γ := Γ₀) ((Δ.snoc (.coprod A B)).snoc B) ((Δ.snoc (.coprod A B)).snoc B)
      knownInr :=
  Fin.cases .bv (Fin.cases (.inr .bv) (fun _ => .bv))

private theorem case_inv {m : Nat} {β : BoundCtx (Ty α) m} {e : Tm Empty Φ m}
    {l r : Tm Empty Φ (m + 1)} {C : Ty α} (h : HasType Φ Γ₀ β (.case e l r) C) :
    ∃ A B, HasType Φ Γ₀ β e (.coprod A B) ∧ HasType Φ Γ₀ (β.snoc A) l C ∧
      HasType Φ Γ₀ (β.snoc B) r C := by
  cases h with
  | case he hl hr => exact ⟨_, _, he, hl, hr⟩

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Opening the left branch after splitting the slot substitutes `inl payload`. -/
private theorem open_left (M : Tm Empty Φ (n + 2)) :
    Tm.instantiate
      ((M.bsubst (Tm.upSub (Fin.cases (.inl (.bv 0)) (fun i => .bv i.succ)))).rename
        (Tm.up (Fin.cases 0 (fun i => i.succ.succ)))) (.bv 0) =
      M.bsubst knownInl := by
  rw [Tm.rename_bsubst, Tm.instantiate, Tm.bsubst_comp]
  apply Tm.bsubst_congr
  intro i
  refine Fin.cases rfl (Fin.cases rfl (fun j => rfl)) i

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem open_right (M : Tm Empty Φ (n + 2)) :
    Tm.instantiate
      ((M.bsubst (Tm.upSub (Fin.cases (.inr (.bv 0)) (fun i => .bv i.succ)))).rename
        (Tm.up (Fin.cases 0 (fun i => i.succ.succ)))) (.bv 0) =
      M.bsubst knownInr := by
  rw [Tm.rename_bsubst, Tm.instantiate, Tm.bsubst_comp]
  apply Tm.bsubst_congr
  intro i
  refine Fin.cases rfl (Fin.cases rfl (fun j => rfl)) i

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem knownInl_idem (M : Tm Empty Φ (n + 2)) :
    (M.bsubst knownInl).bsubst knownInl = M.bsubst knownInl := by
  rw [Tm.bsubst_comp]
  apply Tm.bsubst_congr
  intro i
  refine Fin.cases rfl (Fin.cases rfl (fun j => rfl)) i

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem knownInr_idem (M : Tm Empty Φ (n + 2)) :
    (M.bsubst knownInr).bsubst knownInr = M.bsubst knownInr := by
  rw [Tm.bsubst_comp]
  apply Tm.bsubst_congr
  intro i
  refine Fin.cases rfl (Fin.cases rfl (fun j => rfl)) i

private theorem case_bv_inv {A B C : Ty α} {l r : Tm Empty Φ (n + 2)}
    (h : HasType Φ Γ₀ (Δ.snoc (.coprod A B)) (.case (.bv 0) l r) C) :
    HasType Φ Γ₀ ((Δ.snoc (.coprod A B)).snoc A) l C ∧
      HasType Φ Γ₀ ((Δ.snoc (.coprod A B)).snoc B) r C := by
  cases h with
  | case he hl hr =>
    cases he
    exact ⟨hl, hr⟩

private theorem case_inl_inv {m : Nat} {β : BoundCtx (Ty α) (m + 1)} {A C : Ty α}
    (hA : β.get 0 = A) {l r : Tm Empty Φ (m + 2)}
    (h : HasType Φ Γ₀ β (.case (.inl (.bv 0)) l r) C) :
    HasType Φ Γ₀ (β.snoc A) l C ∧ ∃ B, HasType Φ Γ₀ (β.snoc B) r C := by
  cases h with
  | case he hl hr =>
    cases he with
    | inl ha =>
      cases ha
      subst hA
      exact ⟨hl, _, hr⟩

private theorem case_inr_inv {m : Nat} {β : BoundCtx (Ty α) (m + 1)} {B C : Ty α}
    (hB : β.get 0 = B) {l r : Tm Empty Φ (m + 2)}
    (h : HasType Φ Γ₀ β (.case (.inr (.bv 0)) l r) C) :
    (∃ A, HasType Φ Γ₀ (β.snoc A) l C) ∧ HasType Φ Γ₀ (β.snoc B) r C := by
  cases h with
  | case he hl hr =>
    cases he with
    | inr hb =>
      cases hb
      subst hB
      exact ⟨⟨_, hl⟩, hr⟩

/-- Reduce a left branch after splitting: case beta, then let beta on the payload. -/
private theorem reduce_left {m : Nat} {β : BoundCtx (Ty α) (m + 1)} {A C : Ty α}
    (hA : β.get 0 = A) {l r : Tm Empty Φ (m + 2)}
    (h : HasType Φ Γ₀ β (.case (.inl (.bv 0)) l r) C) :
    Equiv pe Γ₀ β (.case (.inl (.bv 0)) l r) (Tm.instantiate l (.bv 0)) C := by
  obtain ⟨hl, B, hr⟩ := case_inl_inv hA h
  have slot : HasType Φ Γ₀ β (.bv 0) A := hA ▸ .bv
  exact (Equiv.caseBetaL slot hl hr).trans (Equiv.letBeta .bv slot hl)

private theorem reduce_right {m : Nat} {β : BoundCtx (Ty α) (m + 1)} {B C : Ty α}
    (hB : β.get 0 = B) {l r : Tm Empty Φ (m + 2)}
    (h : HasType Φ Γ₀ β (.case (.inr (.bv 0)) l r) C) :
    Equiv pe Γ₀ β (.case (.inr (.bv 0)) l r) (Tm.instantiate r (.bv 0)) C := by
  obtain ⟨⟨A, hl⟩, hr⟩ := case_inr_inv hB h
  have slot : HasType Φ Γ₀ β (.bv 0) B := hB ▸ .bv
  exact (Equiv.caseBetaR slot hl hr).trans (Equiv.letBeta .bv slot hr)

/-- Inside the left branch of a case on a sum slot, the slot is `inl` of the
payload; inside the right branch it is `inr` of the payload. -/
theorem case_known {A B C : Ty α} {M R : Tm Empty Φ (n + 2)}
    (hM : HasType Φ Γ₀ ((Δ.snoc (.coprod A B)).snoc A) M C)
    (hR : HasType Φ Γ₀ ((Δ.snoc (.coprod A B)).snoc B) R C) :
    Equiv pe Γ₀ (Δ.snoc (.coprod A B)) (.case (.bv 0) M R)
      (.case (.bv 0) (M.bsubst knownInl) (R.bsubst knownInr)) C := by
  have hM' := hM.bsubst knownInl_typed
  have hR' := hR.bsubst knownInr_typed
  have slot : HasType Φ Γ₀ (Δ.snoc (.coprod A B)) (.bv 0) (.coprod A B) := .bv
  have left := Stop.Pure.PureProofs.equiv_of_allTrue (pe := pe) (split_slot (.case slot hM hR))
  have right := Stop.Pure.PureProofs.equiv_of_allTrue (pe := pe)
    (split_slot (.case slot hM' hR'))
  obtain ⟨hXL, hYL⟩ := case_bv_inv left.hasType.2
  obtain ⟨hXR, hYR⟩ := case_bv_inv right.hasType.2
  have xl := reduce_left (pe := pe) rfl hXL
  have xr := reduce_left (pe := pe) rfl hXR
  have yl := reduce_right (pe := pe) rfl hYL
  have yr := reduce_right (pe := pe) rfl hYR
  rw [open_left] at xl
  rw [open_left, knownInl_idem] at xr
  rw [open_right] at yl
  rw [open_right, knownInr_idem] at yr
  exact left.trans ((Equiv.case (.refl slot) (xl.trans xr.symm) (yl.trans yr.symm)).trans
    right.symm)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumProofs
