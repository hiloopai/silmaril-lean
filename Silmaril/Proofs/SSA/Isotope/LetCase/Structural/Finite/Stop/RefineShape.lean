module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Shape

/-! # Shape extensionality for directed refinement

The equational `shape_ext` carries over to refinement over any primitive
theory `Q` that is stable under typed bound renaming (`RenameStable`). The
decompositions of a slot are exact equations, and refinement is a congruence. -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (AbortEquiv Equiv HasType Refinement Tm TypedRelation TypedRenaming)
open Reply (Γ₀ specialize)
open scoped LetSeq.StraightLine.Structural

variable {α Φ : Type} [HasTy Φ (Ty α)]
set_option backward.isDefEq.respectTransparency false

/-- A primitive theory stable under typed bound renaming. -/
@[expose] def RenameStable (Q : TypedRelation Empty Φ (Ty α)) : Prop :=
  ∀ {n m : Nat} {β : BoundCtx (Ty α) n} {β' : BoundCtx (Ty α) m} {a b : Tm Empty Φ n} {A : Ty α}
    (ρ : TypedRenaming β β'), Q β a b A → Q β' (Tm.rename ρ.toFun a) (Tm.rename ρ.toFun b) A

variable {Q : TypedRelation Empty Φ (Ty α)}

local notation "Ref" => Refinement false Γ₀ Q

theorem refine_rename (hQ : RenameStable Q) {n m : Nat} {β : BoundCtx (Ty α) n}
    {β' : BoundCtx (Ty α) m} {a b : Tm Empty Φ n} {A : Ty α}
    (h : Ref β a b A) (ρ : TypedRenaming β β') :
    Ref β' (Tm.rename ρ.toFun a) (Tm.rename ρ.toFun b) A := by
  induction h generalizing m with
  | equiv h => exact .equiv (h.rename ρ)
  | primitive law ha hb => exact .primitive (hQ ρ law) (ha.rename ρ) (hb.rename ρ)
  | trans _ _ iha ihb => exact .trans (iha ρ) (ihb ρ)
  | op _ ih => exact .op (ih ρ)
  | let₁ _ _ iha ihb => exact .let₁ (iha ρ) (ihb (BoundCtx.Renaming.up ρ _))
  | pair _ _ iha ihb => exact .pair (iha ρ) (ihb ρ)
  | let₂ _ _ iha ihb => exact .let₂ (iha ρ) (ihb (BoundCtx.Renaming.up (BoundCtx.Renaming.up ρ _) _))
  | inl _ ih => exact .inl (ih ρ)
  | inr _ ih => exact .inr (ih ρ)
  | case _ _ _ ihe ihl ihr =>
    exact .case (ihe ρ) (ihl (BoundCtx.Renaming.up ρ _)) (ihr (BoundCtx.Renaming.up ρ _))
  | abort _ ih => exact .abort (ih ρ)

theorem refine_lift (hQ : RenameStable Q) {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm Empty Φ n} {A X : Ty α} (h : Ref β a b A) : Ref (β.snoc X) a.lift b.lift A :=
  refine_rename hQ h (BoundCtx.Renaming.succ β X)

theorem refine_underBinder (hQ : RenameStable Q) {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm Empty Φ (n + 1)} {A X Y : Ty α} (h : Ref (β.snoc Y) a b A) :
    Ref ((β.snoc X).snoc Y) a.underBinder b.underBinder A :=
  refine_rename hQ h (BoundCtx.Renaming.underBinder β X Y)

theorem refine_underTwoBinders (hQ : RenameStable Q) {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm Empty Φ (n + 2)} {A X Y Z : Ty α} (h : Ref ((β.snoc Y).snoc Z) a b A) :
    Ref (((β.snoc X).snoc Y).snoc Z) a.underTwoBinders b.underTwoBinders A :=
  refine_rename hQ h (BoundCtx.Renaming.underTwoBinders β X Y Z)

theorem refine_pull_slot {m : Nat} {E : BoundCtx (Ty α) m} {k : Fin m} {A D : Ty α}
    (hk : E.get k = A) {t u : Tm Empty Φ m} (ht : HasType Φ Γ₀ E t D) (hu : HasType Φ Γ₀ E u D)
    (h : Ref (E.snoc A) (t.bsubst (pull k)) (u.bsubst (pull k)) D) : Ref E t u D :=
  (Refinement.equiv (pull_equiv hk ht)).trans
    ((Refinement.let₁ (Refinement.refl (hk ▸ .bv)) h).trans (.equiv (pull_equiv hk hu).symm))

/-- **Shape extensionality for refinement** over a renaming-stable theory. -/
theorem refine_shape_ext (hQ : RenameStable Q) (X : Ty α) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {D : Ty α} {t u : Tm Empty Φ (n + 1)}
    (dt : HasType Φ Γ₀ (Γ.snoc X) t D) (du : HasType Φ Γ₀ (Γ.snoc X) u D)
    (h : ∀ s : Shape X, Ref (s.extend Γ).2 (s.open Γ t) (s.open Γ u) D) :
    Ref (Γ.snoc X) t u D := by
  induction X generalizing n with
  | base a =>
    have := h (.atom a)
    rwa [atom_open, atom_open] at this
  | unit =>
    exact (Refinement.equiv (unit_replay dt)).trans
      ((refine_lift hQ (h .unit)).trans (.equiv (unit_replay du).symm))
  | empty => exact .equiv (empty_slot dt du)
  | coprod A B iha ihb =>
    have left := iha (dt.bsubst (Fin.cases (.inl .bv) (fun _ => .bv)))
      (du.bsubst (Fin.cases (.inl .bv) (fun _ => .bv))) (fun s => by
        have := h (.inl s)
        rwa [inl_open, inl_open] at this)
    have right := ihb (dt.bsubst (Fin.cases (.inr .bv) (fun _ => .bv)))
      (du.bsubst (Fin.cases (.inr .bv) (fun _ => .bv))) (fun s => by
        have := h (.inr s)
        rwa [inr_open, inr_open] at this)
    exact (Refinement.equiv (split_slot dt)).trans
      ((Refinement.case (Refinement.refl .bv) (refine_underBinder hQ left)
        (refine_underBinder hQ right)).trans (.equiv (split_slot du).symm))
  | product A B iha ihb =>
    have pt := pairBody_typed dt
    have pu := pairBody_typed du
    have parts : Ref ((Γ.snoc A).snoc B) (pairBody t) (pairBody u) D := by
      apply ihb pt pu
      intro s₂
      have hk : (s₂.extend (Γ.snoc A)).2.get ((s₂.weaken (Γ.snoc A)).toFun 0) = A :=
        (s₂.weaken (Γ.snoc A)).typed 0
      have qt := s₂.open_typed pt
      have qu := s₂.open_typed pu
      apply refine_pull_slot hk qt qu
      apply iha (pull_typed hk qt) (pull_typed hk qu)
      intro s₁
      have hp := refine_rename hQ (h (.pair s₁ s₂))
        (s₁.extendRen (s₂.extendRen (BoundCtx.Renaming.succ Γ A)))
      rwa [← pair_open, ← pair_open] at hp
    exact (Refinement.equiv (pair_replay dt)).trans
      ((Refinement.let₂ (Refinement.refl .bv) (refine_underTwoBinders hQ parts)).trans
        (.equiv (pair_replay du).symm))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
