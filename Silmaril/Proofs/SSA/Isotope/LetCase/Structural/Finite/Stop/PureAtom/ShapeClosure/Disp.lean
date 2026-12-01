module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeClosure.Defs

/-! # Proofs for the typed shape dispatch

- `disp_typed`: typing from the typings of the continuations.
- `disp_congr`: repaired congruence in the continuations.
- `disp_eta`: every typed term over `Γ.snoc R` is natively the dispatch of
  its own shape openings. This is shape extensionality made constructive.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeDispProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀ specialize)
open MixedProofs (allTrue abortEquiv_rename_at abortEquiv_lift_at abortEquiv_underBinder_at
  abortEquiv_underTwoBinders_at pull_slot_at)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

omit [HasEff Φ ε] in
theorem slotA_typed {A B : Ty α} (s₂ : Shape B) {n : Nat} (Γ : BoundCtx (Ty α) n) :
    HasType Φ Γ₀ (s₂.extend (Γ.snoc A)).2
      (.bv ((s₂.weaken (Γ.snoc A)).toFun 0) : Tm Empty Φ (s₂.extend (Γ.snoc A)).1) A := by
  have hk : (s₂.extend (Γ.snoc A)).2.get ((s₂.weaken (Γ.snoc A)).toFun 0) = A :=
    (s₂.weaken (Γ.snoc A)).typed 0
  have h0 : HasType Φ Γ₀ (s₂.extend (Γ.snoc A)).2
      (.bv ((s₂.weaken (Γ.snoc A)).toFun 0) : Tm Empty Φ (s₂.extend (Γ.snoc A)).1)
      ((s₂.extend (Γ.snoc A)).2.get ((s₂.weaken (Γ.snoc A)).toFun 0)) := .bv
  rw [hk] at h0
  exact h0

omit [HasEff Φ ε] in
theorem disp_typed : (R : Ty α) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    {k : (s : Shape R) → Tm Empty Φ (s.extend Γ).1} → {D : Ty α} →
    (∀ s, HasType Φ Γ₀ (s.extend Γ).2 (k s) D) → HasType Φ Γ₀ (Γ.snoc R) (Shape.disp R Γ k) D
  | .base a, _, _, _, _, hk => hk (.atom a)
  | .unit, _, Γ, _, _, hk => (hk .unit).rename (BoundCtx.Renaming.succ Γ .unit)
  | .empty, _, _, _, _, _ => .abort .bv
  | .coprod A B, _, _, _, _, hk =>
    .case .bv (disp_typed A (fun s => hk (.inl s))).underBinder
      (disp_typed B (fun s => hk (.inr s))).underBinder
  | .product A B, _, Γ, k, _, hk =>
    .let₂ .bv (disp_typed B (k := fun s₂ =>
        .let₁ (.bv ((s₂.weaken (Γ.snoc A)).toFun 0))
          (Shape.disp A (s₂.extend (Γ.snoc A)).2 (fun s₁ =>
            (k (.pair s₁ s₂)).rename (Shape.pairRen s₁ s₂ Γ).toFun))) (fun s₂ =>
      .let₁ (slotA_typed s₂ Γ)
        (disp_typed A (fun s₁ => (hk (.pair s₁ s₂)).rename (Shape.pairRen s₁ s₂ Γ))))).underTwoBinders

/-- **Congruence.** -/
theorem disp_congr : (R : Ty α) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    {k k' : (s : Shape R) → Tm Empty Φ (s.extend Γ).1} → {D : Ty α} →
    (∀ s, AbortEquiv pe Γ₀ (s.extend Γ).2 (k s) (k' s) D) →
      AbortEquiv pe Γ₀ (Γ.snoc R) (Shape.disp R Γ k) (Shape.disp R Γ k') D
  | .base a, _, _, _, _, _, h => h (.atom a)
  | .unit, _, _, _, _, _, h => abortEquiv_lift_at (h .unit)
  | .empty, _, _, _, _, _, _ => Refinement.refl (.abort .bv)
  | .coprod A B, _, _, _, _, _, h =>
    Refinement.case (Refinement.refl .bv) (abortEquiv_underBinder_at (disp_congr A (fun s => h (.inl s))))
      (abortEquiv_underBinder_at (disp_congr B (fun s => h (.inr s))))
  | .product A B, _, Γ, _, _, _, h =>
    Refinement.let₂ (Refinement.refl .bv) (abortEquiv_underTwoBinders_at (disp_congr B (fun s₂ =>
      Refinement.let₁ (Refinement.refl (slotA_typed s₂ Γ))
        (disp_congr A (fun s₁ => abortEquiv_rename_at (h (.pair s₁ s₂)) (Shape.pairRen s₁ s₂ Γ))))))

/-- **Eta.** A typed term over `Γ.snoc R` is natively the dispatch of its own
shape openings. -/
theorem disp_eta : (R : Ty α) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → {D : Ty α} →
    {t : Tm Empty Φ (n + 1)} → HasType Φ Γ₀ (Γ.snoc R) t D →
      AbortEquiv pe Γ₀ (Γ.snoc R) t (Shape.disp R Γ (fun s => s.open Γ t)) D
  | .base a, _, Γ, _, t, _ => by
    change AbortEquiv pe Γ₀ _ t ((Shape.atom a).open Γ t) _
    rw [atom_open]
    exact Refinement.refl ‹_›
  | .unit, _, Γ, _, t, dt => by
    have := allTrue (pe := pe) (unit_replay dt)
    exact this
  | .empty, _, Γ, _, t, dt => allTrue (empty_slot dt (.abort .bv))
  | .coprod A B, _, Γ, D, t, dt => by
    have tl : HasType Φ Γ₀ (Γ.snoc A) (specialize t (.inl (.bv 0))) D :=
      dt.bsubst (Fin.cases (.inl .bv) (fun _ => .bv))
    have tr : HasType Φ Γ₀ (Γ.snoc B) (specialize t (.inr (.bv 0))) D :=
      dt.bsubst (Fin.cases (.inr .bv) (fun _ => .bv))
    have el := disp_eta A tl
    have er := disp_eta B tr
    refine (allTrue (split_slot dt)).trans (Refinement.case (Refinement.refl .bv)
      (abortEquiv_underBinder_at ?_) (abortEquiv_underBinder_at ?_))
    · refine el.trans (disp_congr A (fun s => ?_))
      change AbortEquiv pe Γ₀ _ (s.open Γ (specialize t (.inl (.bv 0))))
        ((Shape.inl (B := B) s).open Γ t) _
      rw [inl_open]
      exact Refinement.refl (s.open_typed tl)
    · refine er.trans (disp_congr B (fun s => ?_))
      change AbortEquiv pe Γ₀ _ (s.open Γ (specialize t (.inr (.bv 0))))
        ((Shape.inr (A := A) s).open Γ t) _
      rw [inr_open]
      exact Refinement.refl (s.open_typed tr)
  | .product A B, _, Γ, _, t, dt => by
    have pt := pairBody_typed dt
    have inner := disp_eta B pt
    refine (allTrue (pair_replay dt)).trans (Refinement.let₂ (Refinement.refl .bv)
      (abortEquiv_underTwoBinders_at (inner.trans (disp_congr B (fun s₂ => ?_)))))
    have hk : (s₂.extend (Γ.snoc A)).2.get ((s₂.weaken (Γ.snoc A)).toFun 0) = A :=
      (s₂.weaken (Γ.snoc A)).typed 0
    have qt := s₂.open_typed pt
    have pulled := pull_typed hk qt
    refine (allTrue (pull_equiv hk qt)).trans (Refinement.let₁ (Refinement.refl (slotA_typed s₂ Γ))
      ((disp_eta A pulled).trans (disp_congr A (fun s₁ => ?_))))
    change AbortEquiv pe Γ₀ _ _ (((Shape.pair s₁ s₂).open Γ t).rename
      (s₁.extendRen (s₂.extendRen (BoundCtx.Renaming.succ Γ A))).toFun) _
    rw [← pair_open]
    exact Refinement.refl ((s₁.open_typed pulled))

/-- **Constructive shape extensionality.** Repaired equality at a slot of any
type follows from equality at every outer shape, through the dispatch of the
openings. -/
theorem disp_ext (R : Ty α) {n : Nat} {Γ : BoundCtx (Ty α) n} {D : Ty α}
    {t u : Tm Empty Φ (n + 1)} (dt : HasType Φ Γ₀ (Γ.snoc R) t D) (du : HasType Φ Γ₀ (Γ.snoc R) u D)
    (h : ∀ s : Shape R, AbortEquiv pe Γ₀ (s.extend Γ).2 (s.open Γ t) (s.open Γ u) D) :
    AbortEquiv pe Γ₀ (Γ.snoc R) t u D :=
  (disp_eta R dt).trans ((disp_congr R h).trans (AbortEquiv.symm (disp_eta R du)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeDispProofs
