module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Shape
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.RefineShape

/-! # Shape extensionality for refinement at any purity test

#8150's `refine_shape_ext` is stated for the all-effectful signature. The
structural equations behind it call no primitive, so they transport to every
purity test (`allTrue`), and refinement over a renaming-stable theory `Q` is a
congruence at every purity test.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProdProofs

open LocallyNameless (AbortEquiv AbortSequence Equiv HasType Refinement Tm TypedRelation
  TypedRenaming)
open Reply (Γ₀)
open MixedProofs (allTrue)
open scoped LetSeq.StraightLine.Structural

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {Q : TypedRelation Empty Φ (Ty α)}
set_option backward.isDefEq.respectTransparency false

/-- A repaired equation is a refinement over any theory containing abort sequencing. -/
theorem refine_of_abortEquiv_at (hQ : ∀ {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ n}
      {A : Ty α}, AbortSequence Γ₀ β a b A → Q β a b A)
    {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ n} {A : Ty α}
    (h : AbortEquiv pe Γ₀ β a b A) : Refinement pe Γ₀ Q β a b A :=
  h.monotone hQ

/-- Refinement at any purity test admits every typed bound renaming. -/
theorem refine_rename_at (hQ : RenameStable Q) {n m : Nat} {β : BoundCtx (Ty α) n}
    {β' : BoundCtx (Ty α) m} {a b : Tm Empty Φ n} {A : Ty α}
    (h : Refinement pe Γ₀ Q β a b A) (ρ : TypedRenaming β β') :
    Refinement pe Γ₀ Q β' (Tm.rename ρ.toFun a) (Tm.rename ρ.toFun b) A := by
  induction h generalizing m with
  | equiv h => exact .equiv (h.rename ρ)
  | primitive law ha hb => exact .primitive (hQ ρ law) (ha.rename ρ) (hb.rename ρ)
  | trans _ _ iha ihb => exact .trans (iha ρ) (ihb ρ)
  | op _ ih => exact .op (ih ρ)
  | let₁ _ _ iha ihb => exact .let₁ (iha ρ) (ihb (BoundCtx.Renaming.up ρ _))
  | pair _ _ iha ihb => exact .pair (iha ρ) (ihb ρ)
  | let₂ _ _ iha ihb =>
    exact .let₂ (iha ρ) (ihb (BoundCtx.Renaming.up (BoundCtx.Renaming.up ρ _) _))
  | inl _ ih => exact .inl (ih ρ)
  | inr _ ih => exact .inr (ih ρ)
  | case _ _ _ ihe ihl ihr =>
    exact .case (ihe ρ) (ihl (BoundCtx.Renaming.up ρ _)) (ihr (BoundCtx.Renaming.up ρ _))
  | abort _ ih => exact .abort (ih ρ)

variable (hS : ∀ {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ n} {A : Ty α},
  AbortSequence Γ₀ β a b A → Q β a b A)

include hS in
/-- An all-effectful native equation is a refinement at purity test `pe`. -/
theorem refine_allTrue {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ n} {A : Ty α}
    (h : Equiv (ε := Bool) false Γ₀ β a b A) : Refinement pe Γ₀ Q β a b A :=
  refine_of_abortEquiv_at hS (allTrue h)

include hS in
theorem refine_pull_slot_at {m : Nat} {E : BoundCtx (Ty α) m} {k : Fin m} {A D : Ty α}
    (hk : E.get k = A) {t u : Tm Empty Φ m} (ht : HasType Φ Γ₀ E t D) (hu : HasType Φ Γ₀ E u D)
    (h : Refinement pe Γ₀ Q (E.snoc A) (t.bsubst (pull k)) (u.bsubst (pull k)) D) :
    Refinement pe Γ₀ Q E t u D :=
  (refine_allTrue hS (pull_equiv hk ht)).trans
    ((Refinement.let₁ (Refinement.refl (hk ▸ .bv)) h).trans
      (refine_allTrue hS (pull_equiv hk hu).symm))

include hS in
/-- **Shape extensionality for refinement at purity test `pe`.** -/
theorem refine_shape_ext_at (hQ : RenameStable Q) (X : Ty α) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {D : Ty α} {t u : Tm Empty Φ (n + 1)}
    (dt : HasType Φ Γ₀ (Γ.snoc X) t D) (du : HasType Φ Γ₀ (Γ.snoc X) u D)
    (h : ∀ s : Shape X, Refinement pe Γ₀ Q (s.extend Γ).2 (s.open Γ t) (s.open Γ u) D) :
    Refinement pe Γ₀ Q (Γ.snoc X) t u D := by
  induction X generalizing n with
  | base a =>
    have := h (.atom a)
    rwa [atom_open, atom_open] at this
  | unit =>
    exact (refine_allTrue hS (unit_replay dt)).trans
      ((refine_rename_at hQ (h .unit) (BoundCtx.Renaming.succ Γ _)).trans
        (refine_allTrue hS (unit_replay du).symm))
  | empty => exact refine_allTrue hS (empty_slot dt du)
  | coprod A B iha ihb =>
    have left := iha (dt.bsubst (Fin.cases (.inl .bv) (fun _ => .bv)))
      (du.bsubst (Fin.cases (.inl .bv) (fun _ => .bv))) (fun s => by
        have := h (.inl s)
        rwa [inl_open, inl_open] at this)
    have right := ihb (dt.bsubst (Fin.cases (.inr .bv) (fun _ => .bv)))
      (du.bsubst (Fin.cases (.inr .bv) (fun _ => .bv))) (fun s => by
        have := h (.inr s)
        rwa [inr_open, inr_open] at this)
    exact (refine_allTrue hS (split_slot dt)).trans
      ((Refinement.case (Refinement.refl .bv)
        (refine_rename_at hQ left (BoundCtx.Renaming.underBinder Γ _ _))
        (refine_rename_at hQ right (BoundCtx.Renaming.underBinder Γ _ _))).trans
        (refine_allTrue hS (split_slot du).symm))
  | product A B iha ihb =>
    have pt := pairBody_typed dt
    have pu := pairBody_typed du
    have parts : Refinement pe Γ₀ Q ((Γ.snoc A).snoc B) (pairBody t) (pairBody u) D := by
      apply ihb pt pu
      intro s₂
      have hk : (s₂.extend (Γ.snoc A)).2.get ((s₂.weaken (Γ.snoc A)).toFun 0) = A :=
        (s₂.weaken (Γ.snoc A)).typed 0
      have qt := s₂.open_typed pt
      have qu := s₂.open_typed pu
      apply refine_pull_slot_at hS hk qt qu
      apply iha (pull_typed hk qt) (pull_typed hk qu)
      intro s₁
      have hp := refine_rename_at hQ (h (.pair s₁ s₂))
        (s₁.extendRen (s₂.extendRen (BoundCtx.Renaming.succ Γ A)))
      rwa [← pair_open, ← pair_open] at hp
    exact (refine_allTrue hS (pair_replay dt)).trans
      ((Refinement.let₂ (Refinement.refl .bv)
        (refine_rename_at hQ parts (BoundCtx.Renaming.underTwoBinders Γ _ _ _))).trans
        (refine_allTrue hS (pair_replay du).symm))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProdProofs
