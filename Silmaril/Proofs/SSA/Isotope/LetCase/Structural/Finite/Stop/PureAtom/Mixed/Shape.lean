module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Shape
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional

/-! # Shape extensionality at any purity test

The structural equations behind shape extensionality call no primitive, so
they hold in the all-effectful signature and transport to every purity test.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedProofs

open LocallyNameless (AbortEquiv Equiv HasType Refinement Tm TypedRenaming)
open Reply (Γ₀)
open scoped LetSeq.StraightLine.Structural

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

/-- An all-effectful native equation holds at purity test `pe`. -/
theorem allTrue {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ n} {A : Ty α}
    (h : Equiv (ε := Bool) false Γ₀ β a b A) : AbortEquiv pe Γ₀ β a b A :=
  Stop.Pure.abortEquiv_of_allTrue (.equiv h)

/-- Repaired equations at any purity test admit every typed bound renaming. -/
theorem abortEquiv_rename_at {n m : Nat} {β : BoundCtx (Ty α) n} {β' : BoundCtx (Ty α) m}
    {a b : Tm Empty Φ n} {A : Ty α}
    (h : AbortEquiv pe Γ₀ β a b A) (ρ : TypedRenaming β β') :
    AbortEquiv pe Γ₀ β' (Tm.rename ρ.toFun a) (Tm.rename ρ.toFun b) A := by
  induction h generalizing m with
  | equiv h => exact .equiv (h.rename ρ)
  | primitive law ha hb =>
    cases law with
    | sequence h =>
      exact .primitive (.sequence (h.rename ρ)) (ha.rename ρ) (hb.rename ρ)
    | unsequence h =>
      exact .primitive (.unsequence (h.rename ρ)) (ha.rename ρ) (hb.rename ρ)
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

theorem abortEquiv_lift_at {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ n} {A X : Ty α}
    (h : AbortEquiv pe Γ₀ β a b A) : AbortEquiv pe Γ₀ (β.snoc X) a.lift b.lift A :=
  abortEquiv_rename_at h (BoundCtx.Renaming.succ β X)

theorem abortEquiv_underBinder_at {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ (n + 1)}
    {A X Y : Ty α} (h : AbortEquiv pe Γ₀ (β.snoc Y) a b A) :
    AbortEquiv pe Γ₀ ((β.snoc X).snoc Y) a.underBinder b.underBinder A :=
  abortEquiv_rename_at h (BoundCtx.Renaming.underBinder β X Y)

theorem abortEquiv_underTwoBinders_at {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm Empty Φ (n + 2)} {A X Y Z : Ty α}
    (h : AbortEquiv pe Γ₀ ((β.snoc Y).snoc Z) a b A) :
    AbortEquiv pe Γ₀ (((β.snoc X).snoc Y).snoc Z) a.underTwoBinders b.underTwoBinders A :=
  abortEquiv_rename_at h (BoundCtx.Renaming.underTwoBinders β X Y Z)

theorem pull_slot_at {m : Nat} {E : BoundCtx (Ty α) m} {k : Fin m} {A D : Ty α}
    (hk : E.get k = A) {t u : Tm Empty Φ m} (ht : HasType Φ Γ₀ E t D) (hu : HasType Φ Γ₀ E u D)
    (h : AbortEquiv pe Γ₀ (E.snoc A) (t.bsubst (pull k)) (u.bsubst (pull k)) D) :
    AbortEquiv pe Γ₀ E t u D :=
  (allTrue (pull_equiv hk ht)).trans
    ((Refinement.let₁ (Refinement.refl (hk ▸ .bv)) h).trans
      (AbortEquiv.symm (allTrue (pull_equiv hk hu))))

/-- Shape extensionality at purity test `pe`. -/
theorem shape_ext_at (X : Ty α) {n : Nat} {Γ : BoundCtx (Ty α) n} {D : Ty α}
    {t u : Tm Empty Φ (n + 1)}
    (dt : HasType Φ Γ₀ (Γ.snoc X) t D) (du : HasType Φ Γ₀ (Γ.snoc X) u D)
    (h : ∀ s : Shape X, AbortEquiv pe Γ₀ (s.extend Γ).2 (s.open Γ t) (s.open Γ u) D) :
    AbortEquiv pe Γ₀ (Γ.snoc X) t u D := by
  induction X generalizing n with
  | base a =>
    have := h (.atom a)
    rwa [atom_open, atom_open] at this
  | unit =>
    exact (allTrue (unit_replay dt)).trans
      ((abortEquiv_lift_at (h .unit)).trans (AbortEquiv.symm (allTrue (unit_replay du))))
  | empty => exact allTrue (empty_slot dt du)
  | coprod A B iha ihb =>
    have left := iha (dt.bsubst (Fin.cases (.inl .bv) (fun _ => .bv)))
      (du.bsubst (Fin.cases (.inl .bv) (fun _ => .bv))) (fun s => by
        have := h (.inl s)
        rwa [inl_open, inl_open] at this)
    have right := ihb (dt.bsubst (Fin.cases (.inr .bv) (fun _ => .bv)))
      (du.bsubst (Fin.cases (.inr .bv) (fun _ => .bv))) (fun s => by
        have := h (.inr s)
        rwa [inr_open, inr_open] at this)
    exact (allTrue (split_slot dt)).trans
      ((Refinement.case (Refinement.refl .bv) (abortEquiv_underBinder_at left)
        (abortEquiv_underBinder_at right)).trans (AbortEquiv.symm (allTrue (split_slot du))))
  | product A B iha ihb =>
    have pt := pairBody_typed dt
    have pu := pairBody_typed du
    have parts : AbortEquiv pe Γ₀ ((Γ.snoc A).snoc B) (pairBody t) (pairBody u) D := by
      apply ihb pt pu
      intro s₂
      have hk : (s₂.extend (Γ.snoc A)).2.get ((s₂.weaken (Γ.snoc A)).toFun 0) = A :=
        (s₂.weaken (Γ.snoc A)).typed 0
      have qt := s₂.open_typed pt
      have qu := s₂.open_typed pu
      apply pull_slot_at hk qt qu
      apply iha (pull_typed hk qt) (pull_typed hk qu)
      intro s₁
      have hp := abortEquiv_rename_at (h (.pair s₁ s₂))
        (s₁.extendRen (s₂.extendRen (BoundCtx.Renaming.succ Γ A)))
      rwa [← pair_open, ← pair_open] at hp
    exact (allTrue (pair_replay dt)).trans
      ((Refinement.let₂ (Refinement.refl .bv) (abortEquiv_underTwoBinders_at parts)).trans
        (AbortEquiv.symm (allTrue (pair_replay du))))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedProofs
