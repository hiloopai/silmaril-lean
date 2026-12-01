module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional

/-! # Pure products split into their projections

A pure term of a type generated from atoms, unit and products natively equals
the assembly of its projections: unit components are `()` and each product is
the pair of its two `let₂` projections. Only letBeta on pure terms, unit eta,
product eta and product beta are used.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SplitProofs

open LocallyNameless (Derivation Equiv HasType Pure Tm TypedRenaming)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat} {Δ : BoundCtx (Ty α) n}
set_option backward.isDefEq.respectTransparency false

/-- Atom results are product-generated. -/
theorem pureProduct_of_atomic (hpa : PureAtomic (α := α) (Φ := Φ) pe) :
    PureProduct (α := α) (Φ := Φ) pe := fun f hf => by
  obtain ⟨a, h⟩ := hpa f hf
  rw [h]
  exact prodTy_base a

/-- Unit results are product-generated. -/
theorem pureProduct_of_unit (hpu : Stop.Pure.PureUnit (α := α) (Φ := Φ) pe) :
    PureProduct (α := α) (Φ := Φ) pe := fun f hf => by
  rw [hpu f hf]
  exact prodTy_unit

/-- Projecting a literal pair of variables gives the selected variable. -/
private theorem proj_vars {A B C : Ty α} {c : Tm Empty Φ (n + 4)}
    (hc : HasType Φ Γ₀ ((((Δ.snoc A).snoc B).snoc A).snoc B) c C) :
    Equiv pe Γ₀ ((Δ.snoc A).snoc B) (.let₂ (.pair (.bv 1) (.bv 0)) c)
      (Tm.instantiate (Tm.instantiate c (Tm.lift (.bv 0))) (.bv 1)) C := by
  have hx : HasType Φ Γ₀ ((Δ.snoc A).snoc B) (.bv 1) A := .bv
  have hy : HasType Φ Γ₀ ((Δ.snoc A).snoc B) (.bv 0) B := .bv
  have inner := Equiv.letBeta (pureEff := pe) (Pure.bv (ι := 0)).lift hy.lift hc
  have outer := Equiv.letBeta (pureEff := pe) .bv hx inner.hasType.2
  exact (Equiv.pairBeta hx hy hc).trans ((Equiv.let₁ (.refl hx) inner).trans outer)

/-- A product variable is the pair of its projections. -/
theorem var_split {A B : Ty α} :
    Equiv pe Γ₀ (Δ.snoc (.product A B)) (.bv 0 : Tm Empty Φ (n + 1))
      (.pair (.let₂ (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.bv 0))) (.product A B) := by
  let k : Tm Empty Φ (n + 1) := .pair (.let₂ (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.bv 0))
  have dk : HasType Φ Γ₀ (Δ.snoc (.product A B)) k (.product A B) :=
    .pair (.let₂ .bv .bv) (.let₂ .bv .bv)
  have replay := Stop.Pure.PureProofs.equiv_of_allTrue (pe := pe) (pair_replay dk)
  have parts : Equiv pe Γ₀ ((Δ.snoc A).snoc B) (pairBody k) (.pair (.bv 1) (.bv 0))
      (.product A B) :=
    .pair (proj_vars (A := A) (B := B) (c := .bv 1) .bv)
      (proj_vars (A := A) (B := B) (c := .bv 0) .bv)
  have lifted := parts.rename (BoundCtx.Renaming.underTwoBinders Δ (.product A B) A B)
  have eta := Equiv.pairEta (pureEff := pe)
    (HasType.bv (Φ := Φ) (Γ := Γ₀) (β := Δ.snoc (.product A B)) (ι := 0))
  exact (replay.trans ((Equiv.let₂ (.refl .bv) lifted).trans eta)).symm

/-- A pure product equals the pair of its projections. -/
theorem pair_split {A B : Ty α} {t : Tm Empty Φ n} (hp : Pure pe t)
    (ht : HasType Φ Γ₀ Δ t (.product A B)) :
    Equiv pe Γ₀ Δ t (.pair (.let₂ t (.bv 1)) (.let₂ t (.bv 0))) (.product A B) := by
  have body : HasType Φ Γ₀ (Δ.snoc (.product A B))
      (.pair (.let₂ (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.bv 0))) (.product A B) :=
    .pair (.let₂ .bv .bv) (.let₂ .bv .bv)
  have beta := Equiv.letBeta hp ht body
  exact (Equiv.letEta ht).symm.trans ((Equiv.let₁ (.refl ht) (var_split (Φ := Φ))).trans beta)

omit [HasTy Φ (Ty α)] in
theorem projTerm_pure {T : Ty α} {a : α} (p : LeafPath T a) {t : Tm Empty Φ n}
    (h : Pure pe t) : Pure pe (projTerm p t) := by
  induction p generalizing t with
  | here => exact h
  | fst p ih => exact ih (.let₂ h .bv)
  | snd p ih => exact ih (.let₂ h .bv)

theorem projTerm_typed {T : Ty α} {a : α} (p : LeafPath T a) {t : Tm Empty Φ n}
    (h : HasType Φ Γ₀ Δ t T) : HasType Φ Γ₀ Δ (projTerm p t) (.base a) := by
  obtain ⟨d⟩ := Derivation.ofHasType h
  exact (projDerivation p d).toHasType

/-- A pure term of a product-generated type equals its assembly from
projections at the atom leaves. -/
theorem build_equiv : (T : Ty α) → (h : ProdTy T) → {t : Tm Empty Φ n} →
    (leaf : (a : α) → LeafPath T a → Free Φ pe Δ (.base a)) →
    (∀ a p, (leaf a p).term = projTerm p t) → Pure pe t → HasType Φ Γ₀ Δ t T →
    Equiv pe Γ₀ Δ t (Free.build T h leaf).term T
  | .base a, _, t, leaf, hleaf, _, ht => by
    change Equiv pe Γ₀ Δ t (leaf a (.here a)).term _
    rw [hleaf]
    exact .refl ht
  | .unit, _, _, _, _, hp, ht => Stop.Pure.PureProofs.pure_unit hp ht
  | .product A B, h, t, leaf, hleaf, hp, ht => by
    have left := build_equiv A h.1 (t := .let₂ t (.bv 1)) (fun a p => leaf a (.fst p))
      (fun a p => hleaf a (.fst p)) (.let₂ hp .bv) (.let₂ ht .bv)
    have right := build_equiv B h.2 (t := .let₂ t (.bv 0)) (fun a p => leaf a (.snd p))
      (fun a p => hleaf a (.snd p)) (.let₂ hp .bv) (.let₂ ht .bv)
    exact (pair_split hp ht).trans (.pair left right)
  | .coprod _ _, h, _, _, _, _, _ => h.elim
  | .empty, h, _, _, _, _, _ => h.elim

/-- A declared-pure call equals its symbolic assembly. -/
theorem call_equiv (f : Φ) (hf : IsPure pe f) (prod : ProdTy (instrTrg (τ := Ty α) f))
    (x : Free Φ pe Δ (instrSrc (τ := Ty α) f)) (hx : Pure pe x.term)
    (htx : HasType Φ Γ₀ Δ x.term (instrSrc (τ := Ty α) f)) :
    Equiv pe Γ₀ Δ (.op f x.term) (Free.call f hf prod x).term (instrTrg (τ := Ty α) f) :=
  build_equiv _ prod _ (fun _ _ => rfl) (.op hf hx) (.op htx)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SplitProofs
