module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Shape
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Truth
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Model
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

/-- **Native congruence.** -/
theorem disp_congr_equiv : (R : Ty α) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    {k k' : (s : Shape R) → Tm Empty Φ (s.extend Γ).1} → {D : Ty α} →
    (∀ s, Equiv pe Γ₀ (s.extend Γ).2 (k s) (k' s) D) →
      Equiv pe Γ₀ (Γ.snoc R) (Shape.disp R Γ k) (Shape.disp R Γ k') D
  | .base a, _, _, _, _, _, h => h (.atom a)
  | .unit, _, _, _, _, _, h => (h .unit).lift
  | .empty, _, _, _, _, _, _ => .refl (.abort .bv)
  | .coprod A B, _, _, _, _, _, h =>
    Equiv.case (.refl .bv) (disp_congr_equiv A (fun s => h (.inl s))).underBinder
      (disp_congr_equiv B (fun s => h (.inr s))).underBinder
  | .product A B, _, Γ, _, _, _, h =>
    Equiv.let₂ (.refl .bv) (disp_congr_equiv B (fun s₂ =>
      Equiv.let₁ (.refl (slotA_typed s₂ Γ))
        (disp_congr_equiv A (fun s₁ => (h (.pair s₁ s₂)).rename (Shape.pairRen s₁ s₂ Γ))))).underTwoBinders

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

section Naturality

/-- A substitution of the base context extended over a shape's fresh atoms:
old slots go through `σ` and the shape's weakening, fresh atoms to the
corresponding fresh atoms. -/
@[expose] def extSub : {R : Ty α} → (s : Shape R) → {n m : Nat} → (Γ : BoundCtx (Ty α) n) →
    (Γ' : BoundCtx (Ty α) m) → (Fin n → Tm Empty Φ m) → Fin (s.extend Γ).1 → Tm Empty Φ (s.extend Γ').1
  | _, .atom _, _, _, _, _, σ => Tm.upSub σ
  | _, .unit, _, _, _, _, σ => σ
  | _, .pair s₁ s₂, _, _, Γ, Γ', σ =>
      extSub s₁ (s₂.extend Γ).2 (s₂.extend Γ').2 (extSub s₂ Γ Γ' σ)
  | _, .inl s, _, _, Γ, Γ', σ => extSub s Γ Γ' σ
  | _, .inr s, _, _, Γ, Γ', σ => extSub s Γ Γ' σ

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem extSub_weaken : {R : Ty α} → (s : Shape R) → {n m : Nat} → (Γ : BoundCtx (Ty α) n) →
    (Γ' : BoundCtx (Ty α) m) → (σ : Fin n → Tm Empty Φ m) → (i : Fin n) →
      extSub s Γ Γ' σ ((s.weaken Γ).toFun i) = (σ i).rename (s.weaken Γ').toFun
  | _, .atom _, _, _, _, _, _, _ => rfl
  | _, .unit, _, _, _, _, σ, i => (Tm.rename_id (σ i)).symm
  | _, .pair s₁ s₂, _, _, Γ, Γ', σ, i => by
    change extSub s₁ _ _ _ ((s₁.weaken _).toFun ((s₂.weaken Γ).toFun i)) = _
    rw [extSub_weaken s₁, extSub_weaken s₂, Tm.rename_comp]
    rfl
  | _, .inl s, _, _, Γ, Γ', σ, i => extSub_weaken s Γ Γ' σ i
  | _, .inr s, _, _, Γ, Γ', σ, i => extSub_weaken s Γ Γ' σ i

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem extSub_symbol : {R : Ty α} → (s : Shape R) → {n m : Nat} → (Γ : BoundCtx (Ty α) n) →
    (Γ' : BoundCtx (Ty α) m) → (σ : Fin n → Tm Empty Φ m) →
      ((s.symbol Γ).term : Tm Empty Φ _).bsubst (extSub s Γ Γ' σ) = (s.symbol Γ').term
  | _, .atom _, _, _, _, _, _ => rfl
  | _, .unit, _, _, _, _, _ => rfl
  | _, .pair s₁ s₂, _, _, Γ, Γ', σ => by
    have h1 := extSub_symbol s₁ (s₂.extend Γ).2 (s₂.extend Γ').2 (extSub s₂ Γ Γ' σ)
    have h2 : (((s₂.symbol Γ).rename (s₁.weaken (s₂.extend Γ).2)).term : Tm Empty Φ _).bsubst
        (extSub s₁ (s₂.extend Γ).2 (s₂.extend Γ').2 (extSub s₂ Γ Γ' σ)) =
          ((s₂.symbol Γ').rename (s₁.weaken (s₂.extend Γ').2)).term := by
      rw [Symbol.rename_term, Symbol.rename_term, Tm.bsubst_rename]
      simp only [extSub_weaken s₁]
      rw [← Tm.rename_bsubst, extSub_symbol s₂]
    exact congrArg₂ Tm.pair h1 h2
  | _, .inl s, _, _, Γ, Γ', σ => congrArg Tm.inl (extSub_symbol s Γ Γ' σ)
  | _, .inr s, _, _, Γ, Γ', σ => congrArg Tm.inr (extSub_symbol s Γ Γ' σ)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Extending a substitution commutes with extending renamings. -/
theorem extSub_extendRen : {R : Ty α} → (s : Shape R) → {n m n₁ m₁ : Nat} →
    {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} → {Δ : BoundCtx (Ty α) n₁} →
    {Δ' : BoundCtx (Ty α) m₁} → (ρ : BoundCtx.Renaming Γ Δ) → (ρ' : BoundCtx.Renaming Γ' Δ') →
    (σ : Fin n → Tm Empty Φ m) → (τ : Fin n₁ → Tm Empty Φ m₁) →
    (∀ i, τ (ρ.toFun i) = (σ i).rename ρ'.toFun) →
    ∀ x, extSub s Δ Δ' τ ((s.extendRen ρ).toFun x) = (extSub s Γ Γ' σ x).rename (s.extendRen ρ').toFun
  | _, .atom _, _, _, _, _, _, _, _, _, ρ, ρ', σ, τ, h, x => by
    refine Fin.cases ?_ (fun j => ?_) x
    · rfl
    · change Tm.lift (τ (ρ.toFun j)) = (Tm.lift (σ j)).rename _
      rw [h]
      unfold Tm.lift
      rw [Tm.rename_comp, Tm.rename_comp]
      rfl
  | _, .unit, _, _, _, _, _, _, _, _, _, _, _, _, h, x => h x
  | _, .pair s₁ s₂, _, _, _, _, _, _, _, _, ρ, ρ', σ, τ, h, x =>
    extSub_extendRen s₁ (s₂.extendRen ρ) (s₂.extendRen ρ') _ _ (extSub_extendRen s₂ ρ ρ' σ τ h) x
  | _, .inl s, _, _, _, _, _, _, _, _, ρ, ρ', σ, τ, h, x => extSub_extendRen s ρ ρ' σ τ h x
  | _, .inr s, _, _, _, _, _, _, _, _, ρ, ρ', σ, τ, h, x => extSub_extendRen s ρ ρ' σ τ h x

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_bsubst {n m : Nat} (σ : Fin n → Tm Empty Φ m) (t : Tm Empty Φ (n + 1)) :
    (Tm.underBinder t).bsubst (Tm.upSub (Tm.upSub σ)) = Tm.underBinder (t.bsubst (Tm.upSub σ)) := by
  unfold Tm.underBinder
  rw [Tm.bsubst_rename, Tm.rename_bsubst]
  refine Tm.bsubst_congr (fun i => ?_) t
  refine Fin.cases rfl (fun j => ?_) i
  change Tm.lift (Tm.lift (σ j)) = (Tm.lift (σ j)).rename _
  unfold Tm.lift
  rw [Tm.rename_comp, Tm.rename_comp]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underTwoBinders_bsubst {n m : Nat} (σ : Fin n → Tm Empty Φ m) (t : Tm Empty Φ (n + 2)) :
    (Tm.underTwoBinders t).bsubst (Tm.upSub (Tm.upSub (Tm.upSub σ))) =
      Tm.underTwoBinders (t.bsubst (Tm.upSub (Tm.upSub σ))) := by
  unfold Tm.underTwoBinders
  rw [Tm.bsubst_rename, Tm.rename_bsubst]
  refine Tm.bsubst_congr (fun i => ?_) t
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun l => ?_) j) i
  change Tm.lift (Tm.lift (Tm.lift (σ l))) = (Tm.lift (Tm.lift (σ l))).rename _
  unfold Tm.lift
  rw [Tm.rename_comp, Tm.rename_comp, Tm.rename_comp, Tm.rename_comp]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **Substitution naturality.** Substituting into the old context commutes
with dispatch, the substitution extended under the reply slot and each
shape's fresh atoms. -/
theorem disp_bsubst : (R : Ty α) → {n m : Nat} → (Γ : BoundCtx (Ty α) n) → (Γ' : BoundCtx (Ty α) m) →
    (σ : Fin n → Tm Empty Φ m) → (k : (s : Shape R) → Tm Empty Φ (s.extend Γ).1) →
      (Shape.disp R Γ k).bsubst (Tm.upSub σ) =
        Shape.disp R Γ' (fun s => (k s).bsubst (extSub s Γ Γ' σ))
  | .base a, _, _, _, _, _, _ => rfl
  | .unit, _, _, _, _, σ, k => by
    change ((k .unit).rename Fin.succ).bsubst (Tm.upSub σ) = ((k .unit).bsubst σ).rename Fin.succ
    rw [Tm.bsubst_rename, Tm.rename_bsubst]
    rfl
  | .empty, _, _, _, _, _, _ => rfl
  | .coprod A B, _, _, Γ, Γ', σ, k => by
    change Tm.case (.bv 0) ((Shape.disp A Γ _).underBinder.bsubst (Tm.upSub (Tm.upSub σ)))
        ((Shape.disp B Γ _).underBinder.bsubst (Tm.upSub (Tm.upSub σ))) = _
    rw [underBinder_bsubst, underBinder_bsubst, disp_bsubst A Γ Γ' σ, disp_bsubst B Γ Γ' σ]
    rfl
  | .product A B, _, _, Γ, Γ', σ, k => by
    change Tm.let₂ (.bv 0) ((Tm.underTwoBinders _).bsubst (Tm.upSub (Tm.upSub (Tm.upSub σ)))) = _
    rw [underTwoBinders_bsubst, disp_bsubst B (Γ.snoc A) (Γ'.snoc A) (Tm.upSub σ)]
    change _ = Tm.let₂ (.bv 0) (Tm.underTwoBinders (Shape.disp B (Γ'.snoc A) _))
    congr 3
    funext s₂
    change Tm.let₁ ((Tm.bv ((s₂.weaken (Γ.snoc A)).toFun 0)).bsubst _)
        ((Shape.disp A _ _).bsubst (Tm.upSub _)) = _
    rw [disp_bsubst A]
    change Tm.let₁ (extSub s₂ _ _ (Tm.upSub σ) ((s₂.weaken (Γ.snoc A)).toFun 0)) _ = _
    rw [extSub_weaken s₂]
    change Tm.let₁ (Tm.bv ((s₂.weaken (Γ'.snoc A)).toFun 0)) _ = _
    congr 2
    funext s₁
    rw [Tm.bsubst_rename, Tm.rename_bsubst]
    refine Tm.bsubst_congr (fun x => ?_) _
    exact extSub_extendRen s₁ _ _ _ _
      (extSub_extendRen s₂ (BoundCtx.Renaming.succ Γ A) (BoundCtx.Renaming.succ Γ' A) σ
        (Tm.upSub σ) (fun _ => rfl)) x

end Naturality

section Reify

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem lift_inst {n : Nat} (x a : Tm Empty Φ n) : (Tm.lift x).instantiate a = x := by
  unfold Tm.instantiate Tm.lift
  rw [Tm.bsubst_rename]
  exact Tm.bsubst_id x

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem lift_upSub {n m : Nat} (x : Tm Empty Φ n) (σ : Fin n → Tm Empty Φ m) :
    (Tm.lift x).bsubst (Tm.upSub σ) = Tm.lift (x.bsubst σ) := by
  unfold Tm.lift
  rw [Tm.bsubst_rename, Tm.rename_bsubst]
  rfl

/-- A substitution on a shape's context over a new base: base slots by `f`,
fresh atoms by `g` at the corresponding fresh atoms over the old base. -/
@[expose] def relocate : {R : Ty α} → (s : Shape R) → {n n' m : Nat} → (Γ : BoundCtx (Ty α) n) →
    (Γ' : BoundCtx (Ty α) n') → (Fin n' → Tm Empty Φ m) → (Fin (s.extend Γ).1 → Tm Empty Φ m) →
      Fin (s.extend Γ').1 → Tm Empty Φ m
  | _, .atom _, n, _, _, _, _, f, g => Fin.cases (g ⟨0, Nat.succ_pos n⟩) f
  | _, .unit, _, _, _, _, _, f, _ => f
  | _, .pair s₁ s₂, _, _, _, Γ, Γ', f, g =>
      relocate s₁ (s₂.extend Γ).2 (s₂.extend Γ').2
        (relocate s₂ Γ Γ' f (fun x => g ((s₁.weaken (s₂.extend Γ).2).toFun x))) g
  | _, .inl s, _, _, _, Γ, Γ', f, g => relocate s Γ Γ' f g
  | _, .inr s, _, _, _, Γ, Γ', f, g => relocate s Γ Γ' f g

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem relocate_weaken : {R : Ty α} → (s : Shape R) → {n n' m : Nat} → (Γ : BoundCtx (Ty α) n) →
    (Γ' : BoundCtx (Ty α) n') → (f : Fin n' → Tm Empty Φ m) → (g : Fin (s.extend Γ).1 → Tm Empty Φ m) →
    (i : Fin n') → relocate s Γ Γ' f g ((s.weaken Γ').toFun i) = f i
  | _, .atom _, _, _, _, _, _, _, _, _ => rfl
  | _, .unit, _, _, _, _, _, _, _, _ => rfl
  | _, .pair s₁ s₂, _, _, _, Γ, Γ', f, g, i => by
    change relocate s₁ _ _ _ g ((s₁.weaken _).toFun ((s₂.weaken Γ').toFun i)) = f i
    rw [relocate_weaken s₁, relocate_weaken s₂]
  | _, .inl s, _, _, _, Γ, Γ', f, g, i => relocate_weaken s Γ Γ' f g i
  | _, .inr s, _, _, _, Γ, Γ', f, g, i => relocate_weaken s Γ Γ' f g i

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem relocate_symbol : {R : Ty α} → (s : Shape R) → {n n' m : Nat} → (Γ : BoundCtx (Ty α) n) →
    (Γ' : BoundCtx (Ty α) n') → (f : Fin n' → Tm Empty Φ m) → (g : Fin (s.extend Γ).1 → Tm Empty Φ m) →
      ((s.symbol Γ').term : Tm Empty Φ _).bsubst (relocate s Γ Γ' f g) = (s.symbol Γ).term.bsubst g
  | _, .atom _, _, _, _, _, _, _, _ => rfl
  | _, .unit, _, _, _, _, _, _, _ => rfl
  | _, .pair s₁ s₂, _, _, _, Γ, Γ', f, g => by
    have h1 := relocate_symbol s₁ (s₂.extend Γ).2 (s₂.extend Γ').2
      (relocate s₂ Γ Γ' f (fun x => g ((s₁.weaken (s₂.extend Γ).2).toFun x))) g
    have h2 : (((s₂.symbol Γ').rename (s₁.weaken (s₂.extend Γ').2)).term : Tm Empty Φ _).bsubst
        (relocate s₁ (s₂.extend Γ).2 (s₂.extend Γ').2
          (relocate s₂ Γ Γ' f (fun x => g ((s₁.weaken (s₂.extend Γ).2).toFun x))) g) =
        (((s₂.symbol Γ).rename (s₁.weaken (s₂.extend Γ).2)).term : Tm Empty Φ _).bsubst g := by
      rw [Symbol.rename_term, Symbol.rename_term, Tm.bsubst_rename, Tm.bsubst_rename]
      simp only [relocate_weaken s₁]
      exact relocate_symbol s₂ Γ Γ' f _
    exact congrArg₂ Tm.pair h1 h2
  | _, .inl s, _, _, _, Γ, Γ', f, g => congrArg Tm.inl (relocate_symbol s Γ Γ' f g)
  | _, .inr s, _, _, _, Γ, Γ', f, g => congrArg Tm.inr (relocate_symbol s Γ Γ' f g)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem relocate_extendRen : {R : Ty α} → (s : Shape R) → {n n' m : Nat} →
    {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) n'} → (ρ : BoundCtx.Renaming Γ Γ') →
    (f : Fin n' → Tm Empty Φ m) → (g : Fin (s.extend Γ).1 → Tm Empty Φ m) →
    (∀ i, f (ρ.toFun i) = g ((s.weaken Γ).toFun i)) →
    ∀ x, relocate s Γ Γ' f g ((s.extendRen ρ).toFun x) = g x
  | _, .atom _, _, _, _, _, _, ρ, f, g, h, x => by
    refine Fin.cases ?_ (fun j => ?_) x
    · rfl
    · exact h j
  | _, .unit, _, _, _, _, _, _, _, _, h, x => h x
  | _, .pair s₁ s₂, _, _, _, _, _, ρ, f, g, h, x =>
    relocate_extendRen s₁ (s₂.extendRen ρ) _ g
      (relocate_extendRen s₂ ρ f (fun x => g ((s₁.weaken _).toFun x)) h) x
  | _, .inl s, _, _, _, _, _, ρ, f, g, h, x => relocate_extendRen s ρ f g h x
  | _, .inr s, _, _, _, _, _, ρ, f, g, h, x => relocate_extendRen s ρ f g h x

theorem pts_weaken {n m k : Nat} {Γ : BoundCtx (Ty α) n} {E : BoundCtx (Ty α) m}
    {Δ : BoundCtx (Ty α) k} {θ : Fin m → Tm Empty Φ k}
    (hθ : LocallyNameless.PureTypedSubst pe Γ₀ E Δ θ) (W : BoundCtx.Renaming Γ E) :
    LocallyNameless.PureTypedSubst pe Γ₀ Γ Δ (fun i => θ (W.toFun i)) :=
  ⟨fun i => by
    have h := hθ.typed (W.toFun i)
    rwa [W.typed i] at h, fun i => hθ.pure _⟩

theorem relocate_pts : {R : Ty α} → (s : Shape R) → {n n' m : Nat} → {Γ : BoundCtx (Ty α) n} →
    {Γ' : BoundCtx (Ty α) n'} → {Δ : BoundCtx (Ty α) m} → {f : Fin n' → Tm Empty Φ m} →
    {g : Fin (s.extend Γ).1 → Tm Empty Φ m} →
    LocallyNameless.PureTypedSubst pe Γ₀ Γ' Δ f →
    LocallyNameless.PureTypedSubst pe Γ₀ (s.extend Γ).2 Δ g →
      LocallyNameless.PureTypedSubst pe Γ₀ (s.extend Γ').2 Δ (relocate s Γ Γ' f g)
  | _, .atom _, _, _, _, _, _, _, _, _, hf, hg =>
    ⟨fun i => Fin.cases (hg.typed ⟨0, Nat.succ_pos _⟩) (fun j => hf.typed j) i,
      fun i => Fin.cases (hg.pure ⟨0, Nat.succ_pos _⟩) (fun j => hf.pure j) i⟩
  | _, .unit, _, _, _, _, _, _, _, _, hf, _ => hf
  | _, .pair s₁ s₂, _, _, _, _, _, _, _, _, hf, hg =>
    relocate_pts s₁ (relocate_pts s₂ hf (pts_weaken hg (s₁.weaken _))) hg
  | _, .inl s, _, _, _, _, _, _, _, _, hf, hg => relocate_pts s hf hg
  | _, .inr s, _, _, _, _, _, _, _, _, hf, hg => relocate_pts s hf hg

/-- **Reification under substitution.** Substituting a shape's value, built
from images `θ` of its fresh atoms, for the slot of a dispatch gives the
shape's own continuation under `θ`, natively. The pair case follows the
`let₂` and the rebinding `let₁` of the dispatch: `pairBeta` and three beta
steps, the right component's continuation at a relocated substitution, and
the left component's continuation read back through `Shape.pairRen`. -/
theorem disp_reify_sub : (R : Ty α) → {n m : Nat} → {Γ : BoundCtx (Ty α) n} →
    {Δ : BoundCtx (Ty α) m} → {k : (s : Shape R) → Tm Empty Φ (s.extend Γ).1} → {D : Ty α} →
    (∀ s, HasType Φ Γ₀ (s.extend Γ).2 (k s) D) → (s : Shape R) →
    (θ : Fin (s.extend Γ).1 → Tm Empty Φ m) →
    LocallyNameless.PureTypedSubst pe Γ₀ (s.extend Γ).2 Δ θ →
      Equiv pe Γ₀ Δ ((Shape.disp R Γ k).bsubst
        (Fin.cases (((s.symbol Γ).term : Tm Empty Φ _).bsubst θ) (fun i => θ ((s.weaken Γ).toFun i))))
        ((k s).bsubst θ) D
  | .base a, _, _, Γ, _, k, _, hk, .atom _, θ, hθ => by
    convert (LocallyNameless.Equiv.refl (pureEff := pe) ((hk (.atom a)).bsubst hθ.typed)) using 1
    exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) _
  | .unit, _, _, _, _, k, _, hk, .unit, θ, hθ => by
    change Equiv pe Γ₀ _ (((k .unit).rename Fin.succ).bsubst _) _ _
    rw [Tm.bsubst_rename]
    exact .refl ((hk _).bsubst hθ.typed)
  | .coprod A B, _, _, Γ, Δ, k, D, hk, .inl s', θ, hθ => by
    have hv := (symbol_typed (Φ := Φ) (s'.symbol Γ)).bsubst hθ.typed
    have pv : Pure pe (((s'.symbol Γ).term : Tm Empty Φ _).bsubst θ) :=
      (Bool.BoolProofs.symbol_pure (pe := pe) (Φ := Φ) (s'.symbol Γ)).bsubst hθ.pure
    have hS : LocallyNameless.TypedSubst (Φ := Φ) (Γ := Γ₀) (Γ.snoc (.coprod A B)) Δ
        (Fin.cases (.inl (((s'.symbol Γ).term : Tm Empty Φ _).bsubst θ))
          (fun i => θ ((s'.weaken Γ).toFun i))) :=
      fun i => Fin.cases (.inl hv) (fun j => (pts_weaken hθ (s'.weaken Γ)).typed j) i
    have hl := (disp_typed A (fun s => hk (.inl s))).underBinder.bsubst (hS.up A)
    have hr := (disp_typed B (fun s => hk (.inr s))).underBinder.bsubst (hS.up B)
    refine ((Equiv.caseBetaL hv hl hr).trans (Equiv.letBeta pv hv hl)).trans ?_
    have red : Tm.instantiate ((Shape.disp A Γ (fun s => k (.inl s))).underBinder.bsubst
        (Tm.upSub (Fin.cases (.inl (((s'.symbol Γ).term : Tm Empty Φ _).bsubst θ))
          (fun i => θ ((s'.weaken Γ).toFun i))))) (((s'.symbol Γ).term : Tm Empty Φ _).bsubst θ) =
        (Shape.disp A Γ (fun s => k (.inl s))).bsubst
          (Fin.cases (((s'.symbol Γ).term : Tm Empty Φ _).bsubst θ) (fun i => θ ((s'.weaken Γ).toFun i))) := by
      unfold Tm.instantiate Tm.underBinder
      rw [Tm.bsubst_comp, Tm.bsubst_rename]
      exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun j => lift_inst _ _) i) _
    have ih := disp_reify_sub A (fun s => hk (.inl s)) s' θ hθ
    rw [← red] at ih
    exact ih
  | .coprod A B, _, _, Γ, Δ, k, D, hk, .inr s', θ, hθ => by
    have hv := (symbol_typed (Φ := Φ) (s'.symbol Γ)).bsubst hθ.typed
    have pv : Pure pe (((s'.symbol Γ).term : Tm Empty Φ _).bsubst θ) :=
      (Bool.BoolProofs.symbol_pure (pe := pe) (Φ := Φ) (s'.symbol Γ)).bsubst hθ.pure
    have hS : LocallyNameless.TypedSubst (Φ := Φ) (Γ := Γ₀) (Γ.snoc (.coprod A B)) Δ
        (Fin.cases (.inr (((s'.symbol Γ).term : Tm Empty Φ _).bsubst θ))
          (fun i => θ ((s'.weaken Γ).toFun i))) :=
      fun i => Fin.cases (.inr hv) (fun j => (pts_weaken hθ (s'.weaken Γ)).typed j) i
    have hl := (disp_typed A (fun s => hk (.inl s))).underBinder.bsubst (hS.up A)
    have hr := (disp_typed B (fun s => hk (.inr s))).underBinder.bsubst (hS.up B)
    refine ((Equiv.caseBetaR hv hl hr).trans (Equiv.letBeta pv hv hr)).trans ?_
    have red : Tm.instantiate ((Shape.disp B Γ (fun s => k (.inr s))).underBinder.bsubst
        (Tm.upSub (Fin.cases (.inr (((s'.symbol Γ).term : Tm Empty Φ _).bsubst θ))
          (fun i => θ ((s'.weaken Γ).toFun i))))) (((s'.symbol Γ).term : Tm Empty Φ _).bsubst θ) =
        (Shape.disp B Γ (fun s => k (.inr s))).bsubst
          (Fin.cases (((s'.symbol Γ).term : Tm Empty Φ _).bsubst θ) (fun i => θ ((s'.weaken Γ).toFun i))) := by
      unfold Tm.instantiate Tm.underBinder
      rw [Tm.bsubst_comp, Tm.bsubst_rename]
      exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun j => lift_inst _ _) i) _
    have ih := disp_reify_sub B (fun s => hk (.inr s)) s' θ hθ
    rw [← red] at ih
    exact ih
  | .product A B, n, m, Γ, Δ, k, D, hk, .pair s₁ s₂, θ, hθ => by
    let E₂ := (s₂.extend Γ).2
    let E := (s₂.extend (Γ.snoc A)).2
    let v₁ : Tm Empty Φ m := ((s₁.symbol E₂).term : Tm Empty Φ _).bsubst θ
    let v₂ : Tm Empty Φ m := (((s₂.symbol Γ).rename (s₁.weaken E₂)).term : Tm Empty Φ _).bsubst θ
    have hv₁ : HasType Φ Γ₀ Δ v₁ A := (symbol_typed (Φ := Φ) (s₁.symbol E₂)).bsubst hθ.typed
    have hv₂ : HasType Φ Γ₀ Δ v₂ B :=
      (symbol_typed (Φ := Φ) ((s₂.symbol Γ).rename (s₁.weaken E₂))).bsubst hθ.typed
    have pv₁ : Pure pe v₁ := (Bool.BoolProofs.symbol_pure (s₁.symbol E₂)).bsubst hθ.pure
    have pv₂ : Pure pe v₂ :=
      (Bool.BoolProofs.symbol_pure ((s₂.symbol Γ).rename (s₁.weaken E₂))).bsubst hθ.pure
    let W : Fin n → Tm Empty Φ m := fun i => θ ((s₁.weaken E₂).toFun ((s₂.weaken Γ).toFun i))
    have hW := pts_weaken hθ ((s₂.weaken Γ).comp (s₁.weaken E₂))
    let θ₂ : Fin (s₂.extend (Γ.snoc A)).1 → Tm Empty Φ m :=
      relocate s₂ Γ (Γ.snoc A) (Fin.cases v₁ W) (fun x => θ ((s₁.weaken E₂).toFun x))
    have hθ₂ : LocallyNameless.PureTypedSubst pe Γ₀ E Δ θ₂ :=
      relocate_pts s₂ ⟨fun i => Fin.cases hv₁ (fun j => hW.typed j) i, by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact pv₁
        · exact hW.pure j⟩ (pts_weaken hθ (s₁.weaken E₂))
    let θ₁ : Fin (s₁.extend E).1 → Tm Empty Φ m := relocate s₁ E₂ E θ₂ θ
    have hθ₁ : LocallyNameless.PureTypedSubst pe Γ₀ (s₁.extend E).2 Δ θ₁ := relocate_pts s₁ hθ₂ hθ
    let Z : Tm Empty Φ ((s₂.extend (Γ.snoc A)).1 + 1) :=
      Shape.disp A E (fun s₁ => (k (.pair s₁ s₂)).rename (Shape.pairRen s₁ s₂ Γ).toFun)
    have hZ : HasType Φ Γ₀ (E.snoc A) Z D :=
      disp_typed A (fun s₁ => (hk (.pair s₁ s₂)).rename (Shape.pairRen s₁ s₂ Γ))
    let k' : (s : Shape B) → Tm Empty Φ (s.extend (Γ.snoc A)).1 := fun s₂ =>
      .let₁ (.bv ((s₂.weaken (Γ.snoc A)).toFun 0))
        (Shape.disp A (s₂.extend (Γ.snoc A)).2 (fun s₁ =>
          (k (.pair s₁ s₂)).rename (Shape.pairRen s₁ s₂ Γ).toFun))
    have hk' : ∀ s, HasType Φ Γ₀ (s.extend (Γ.snoc A)).2 (k' s) D := fun s =>
      .let₁ (slotA_typed s Γ) (disp_typed A (fun s₁ => (hk (.pair s₁ s)).rename (Shape.pairRen s₁ s Γ)))
    have hY := disp_typed B hk'
    have hS : LocallyNameless.TypedSubst (Φ := Φ) (Γ := Γ₀) (Γ.snoc (.product A B)) Δ
        (Fin.cases (.pair v₁ v₂) W) :=
      fun i => Fin.cases (.pair hv₁ hv₂) (fun j => hW.typed j) i
    have hX : HasType Φ Γ₀ ((Δ.snoc A).snoc B) ((Tm.underTwoBinders (Shape.disp B (Γ.snoc A) k')).bsubst
        (Tm.upSub (Tm.upSub (Fin.cases (.pair v₁ v₂) W)))) D :=
      hY.underTwoBinders.bsubst ((hS.up A).up B)
    -- the destructuring and the lets
    refine ((Equiv.pairBeta hv₁ hv₂ hX).trans (Equiv.letBeta pv₁ hv₁ (.let₁ hv₂.lift hX))).trans ?_
    suffices hF : Equiv pe Γ₀ Δ (Tm.instantiate (Tm.let₁ (Tm.lift v₂)
        ((Tm.underTwoBinders (Shape.disp B (Γ.snoc A) k')).bsubst
          (Tm.upSub (Tm.upSub (Fin.cases (.pair v₁ v₂) W))))) v₁) ((k (.pair s₁ s₂)).bsubst θ) D from hF
    have e1 : Tm.instantiate (Tm.let₁ (Tm.lift v₂) ((Tm.underTwoBinders (Shape.disp B (Γ.snoc A) k')).bsubst
        (Tm.upSub (Tm.upSub (Fin.cases (.pair v₁ v₂) W))))) v₁ =
        Tm.let₁ v₂ (((Tm.underTwoBinders (Shape.disp B (Γ.snoc A) k')).bsubst
          (Tm.upSub (Tm.upSub (Fin.cases (.pair v₁ v₂) W)))).bsubst (Tm.upSub (Fin.cases v₁ Tm.bv))) := by
      change Tm.let₁ ((Tm.lift v₂).instantiate v₁) _ = _
      rw [lift_inst]
    rw [e1]
    have hX' : HasType Φ Γ₀ (Δ.snoc B) (((Tm.underTwoBinders (Shape.disp B (Γ.snoc A) k')).bsubst
        (Tm.upSub (Tm.upSub (Fin.cases (.pair v₁ v₂) W)))).bsubst (Tm.upSub (Fin.cases v₁ Tm.bv))) D :=
      hX.bsubst (LocallyNameless.TypedSubst.up
        (fun i => Fin.cases hv₁ (fun _ => .bv) i : LocallyNameless.TypedSubst (Φ := Φ) (Γ := Γ₀)
          (Δ.snoc A) Δ (Fin.cases v₁ Tm.bv)) B)
    refine (Equiv.letBeta pv₂ hv₂ hX').trans ?_
    have e2 : Tm.instantiate (((Tm.underTwoBinders (Shape.disp B (Γ.snoc A) k')).bsubst
        (Tm.upSub (Tm.upSub (Fin.cases (.pair v₁ v₂) W)))).bsubst (Tm.upSub (Fin.cases v₁ Tm.bv))) v₂ =
        (Shape.disp B (Γ.snoc A) k').bsubst
          (Fin.cases (((s₂.symbol (Γ.snoc A)).term : Tm Empty Φ _).bsubst θ₂)
            (fun i => θ₂ ((s₂.weaken (Γ.snoc A)).toFun i))) := by
      unfold Tm.instantiate Tm.underTwoBinders
      rw [Tm.bsubst_comp, Tm.bsubst_comp, Tm.bsubst_rename]
      refine Tm.bsubst_congr (fun i => ?_) _
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
      · show v₂ = ((s₂.symbol (Γ.snoc A)).term : Tm Empty Φ _).bsubst θ₂
        rw [show ((s₂.symbol (Γ.snoc A)).term : Tm Empty Φ _).bsubst θ₂ = _ from
          relocate_symbol s₂ Γ (Γ.snoc A) (Fin.cases v₁ W) (fun x => θ ((s₁.weaken E₂).toFun x))]
        show (((s₂.symbol Γ).rename (s₁.weaken E₂)).term : Tm Empty Φ _).bsubst θ = _
        rw [Symbol.rename_term, Tm.bsubst_rename]
      · show (Tm.lift v₁).instantiate v₂ = θ₂ ((s₂.weaken (Γ.snoc A)).toFun 0)
        rw [lift_inst]
        exact (relocate_weaken s₂ Γ (Γ.snoc A) (Fin.cases v₁ W) _ 0).symm
      · show Tm.bsubst (fun i => Tm.bsubst (Fin.cases v₂ (fun i => Tm.bv i))
            (Tm.upSub (Fin.cases v₁ Tm.bv) i)) (Tm.lift (Tm.lift (W l))) =
          θ₂ ((s₂.weaken (Γ.snoc A)).toFun l.succ)
        rw [← Tm.bsubst_comp, lift_upSub]
        show (Tm.lift ((Tm.lift (W l)).instantiate v₁)).instantiate v₂ = _
        rw [lift_inst, lift_inst]
        exact (relocate_weaken s₂ Γ (Γ.snoc A) (Fin.cases v₁ W) _ l.succ).symm
    rw [e2]
    -- the right component's continuation
    refine (disp_reify_sub B hk' s₂ θ₂ hθ₂).trans ?_
    have e3 : (k' s₂).bsubst θ₂ = Tm.let₁ v₁ (Z.bsubst (Tm.upSub θ₂)) := by
      change Tm.let₁ (θ₂ ((s₂.weaken (Γ.snoc A)).toFun 0)) _ = _
      rw [show θ₂ ((s₂.weaken (Γ.snoc A)).toFun 0) = v₁ from
        relocate_weaken s₂ Γ (Γ.snoc A) (Fin.cases v₁ W) _ 0]
    rw [e3]
    have hZ' : HasType Φ Γ₀ (Δ.snoc A) (Z.bsubst (Tm.upSub θ₂)) D := hZ.bsubst (hθ₂.typed.up A)
    refine (Equiv.letBeta pv₁ hv₁ hZ').trans ?_
    have e4 : (Z.bsubst (Tm.upSub θ₂)).instantiate v₁ =
        Z.bsubst (Fin.cases (((s₁.symbol E).term : Tm Empty Φ _).bsubst θ₁)
          (fun i => θ₁ ((s₁.weaken E).toFun i))) := by
      unfold Tm.instantiate
      rw [Tm.bsubst_comp]
      refine Tm.bsubst_congr (fun i => ?_) _
      refine Fin.cases ?_ (fun j => ?_) i
      · show v₁ = ((s₁.symbol E).term : Tm Empty Φ _).bsubst θ₁
        exact (relocate_symbol s₁ E₂ E θ₂ θ).symm
      · show (Tm.lift (θ₂ j)).instantiate v₁ = θ₁ ((s₁.weaken E).toFun j)
        rw [lift_inst]
        exact (relocate_weaken s₁ E₂ E θ₂ θ j).symm
    rw [e4]
    -- the left component's continuation, read back through the rebinding
    refine (disp_reify_sub A (fun s₁ => (hk (.pair s₁ s₂)).rename (Shape.pairRen s₁ s₂ Γ)) s₁ θ₁ hθ₁).trans ?_
    have e5 : ((k (.pair s₁ s₂)).rename (Shape.pairRen s₁ s₂ Γ).toFun).bsubst θ₁ = (k (.pair s₁ s₂)).bsubst θ := by
      rw [Tm.bsubst_rename]
      exact Tm.bsubst_congr (fun x => relocate_extendRen s₁ (s₂.extendRen (BoundCtx.Renaming.succ Γ A)) θ₂ θ
        (relocate_extendRen s₂ (BoundCtx.Renaming.succ Γ A) (Fin.cases v₁ W)
          (fun x => θ ((s₁.weaken E₂).toFun x)) (fun _ => rfl)) x) _
    rw [e5]
    exact .refl ((hk _).bsubst hθ.typed)

/-- **Reification.** Opening a dispatch at a shape gives that shape's
continuation, natively. -/
theorem disp_reify (R : Ty α) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {k : (s : Shape R) → Tm Empty Φ (s.extend Γ).1} {D : Ty α}
    (hk : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (k s) D) (s : Shape R) :
    Equiv pe Γ₀ (s.extend Γ).2 (s.open Γ (Shape.disp R Γ k)) (k s) D := by
  have h := disp_reify_sub (pe := pe) R hk s Tm.bv
    ⟨fun _ => .bv, fun _ => .bv⟩
  rw [Tm.bsubst_id, Tm.bsubst_id] at h
  exact h

end Reify

/-- **Constructive shape extensionality.** Repaired equality at a slot of any
type follows from equality at every outer shape, through the dispatch of the
openings. -/
theorem disp_ext (R : Ty α) {n : Nat} {Γ : BoundCtx (Ty α) n} {D : Ty α}
    {t u : Tm Empty Φ (n + 1)} (dt : HasType Φ Γ₀ (Γ.snoc R) t D) (du : HasType Φ Γ₀ (Γ.snoc R) u D)
    (h : ∀ s : Shape R, AbortEquiv pe Γ₀ (s.extend Γ).2 (s.open Γ t) (s.open Γ u) D) :
    AbortEquiv pe Γ₀ (Γ.snoc R) t u D :=
  (disp_eta R dt).trans ((disp_congr R h).trans (AbortEquiv.symm (disp_eta R du)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeDispProofs
