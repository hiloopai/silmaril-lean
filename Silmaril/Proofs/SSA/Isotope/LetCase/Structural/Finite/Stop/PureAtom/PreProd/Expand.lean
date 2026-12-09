module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Run
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Split

/-! # Proofs: expanding a pure call to its atom-result projections

`expandCall g t = let x = t in tuple_p (proj_p (g x))`. The roundtrip
`op (gen g) t ≡ expandCall g t` is derivable from the native equations alone,
not from a semantic equality:
- **argument sequencing**: `op f t ≡ let x = t in op f x` (`let`-eta and
  `bindOp`). The argument runs exactly once, even with no leaf;
- **decoding**: a pure term of a product tree equals the tuple of its leaf
  projections, by pure pair splitting (`let`-beta and pair eta). A unit
  component is `()` by unit eta. Applied to the pure call `g x`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProdProofs

open LocallyNameless (Equiv HasType Pure Tm)
open Reply (Γ₀)
open PreProd (PrSig PTy tupleTm expandCall)
open SplitProofs (pair_split projTerm_typed)

set_option backward.isDefEq.respectTransparency false

section Tuple

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

/-- **Decoding roundtrip**: a pure term of a product tree is the tuple of its
leaf projections. Pairs split by `let`-beta and pair eta; unit by unit eta. -/
theorem tuple_proj_equiv : (T : PTy α) → {n : Nat} → {Δ : BoundCtx (Ty α) n} →
    {t : Tm Empty Φ n} → Pure pe t → HasType Φ Γ₀ Δ t T.ty →
    Equiv pe Γ₀ Δ t (tupleTm T (fun _ p => projTerm p t)) T.ty
  | .atom _, _, _, _, _, ht => .refl ht
  | .unit, _, _, _, hp, ht => Stop.Pure.PureProofs.pure_unit hp ht
  | .pair A B, _, _, t, hp, ht => by
    have left := tuple_proj_equiv A (t := .let₂ t (.bv 1)) (.let₂ hp .bv) (.let₂ ht .bv)
    have right := tuple_proj_equiv B (t := .let₂ t (.bv 0)) (.let₂ hp .bv) (.let₂ ht .bv)
    exact (pair_split hp ht).trans (.pair left right)

/-- The tuple of leaf terms has the tree's type. -/
theorem tupleTm_typed : (T : PTy α) → {n : Nat} → {Δ : BoundCtx (Ty α) n} →
    {leaf : (a : α) → LeafPath T.ty a → Tm Empty Φ n} →
    (∀ a p, HasType Φ Γ₀ Δ (leaf a p) (.base a)) → HasType Φ Γ₀ Δ (tupleTm T leaf) T.ty
  | .atom _, _, _, _, h => h _ _
  | .unit, _, _, _, _ => .unit
  | .pair A B, _, _, _, h => .pair (tupleTm_typed A (fun a p => h a (.fst p)))
      (tupleTm_typed B (fun a p => h a (.snd p)))

end Tuple

variable {G : Type} {α : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α}

local notation "Σ'" => PrSig G gsrc gtrg K P src trg

/-- **Expansion roundtrip**: a pure call equals the single binding of its
argument followed by the tuple of its atom-result projections. The argument
may be effectful; it is sequenced once and never duplicated or discarded. -/
theorem expand_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} (g : G) {t : Tm Empty Σ' n}
    (ht : HasType Σ' Γ₀ Δ t (gsrc g)) :
    Equiv false Γ₀ Δ (.op (.gen g) t) (expandCall g t) (gtrg g).ty := by
  have seq := Stop.Pure.PureProofs.split_argument (pe := false) (Φ := Σ') (.gen g) ht
  have call : HasType Σ' Γ₀ (Δ.snoc (gsrc g)) (.op (.gen g) (.bv 0)) (gtrg g).ty :=
    .op (f := (.gen g : Σ')) .bv
  have body := tuple_proj_equiv (gtrg g) (Pure.op (pureEff := false) (f := (.gen g : Σ')) rfl .bv) call
  exact seq.trans (.let₁ (.refl ht) body)

theorem expand_typed {n : Nat} {Δ : BoundCtx (Ty α) n} (g : G) {t : Tm Empty Σ' n}
    (ht : HasType Σ' Γ₀ Δ t (gsrc g)) : HasType Σ' Γ₀ Δ (expandCall g t) (gtrg g).ty :=
  .let₁ ht (tupleTm_typed (gtrg g) (fun _ p => projTerm_typed p (.op (f := (.gen g : Σ')) .bv)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProdProofs
