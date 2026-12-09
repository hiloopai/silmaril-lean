module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeClosure.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Defs

/-! # Shared mixed prefixes

A `MixedPrefix Φ Δ C Γ` is a program from the root context `Δ` down to one
hole at context `Γ`, built of:
- pure case tests on a symbolic key, entering one branch and keeping the
  other branch (`left`, `right`); the key is pinned on the path;
- effectful requests binding the whole reply (`req`), a pair reply
  destructured (`pair`), or a sum reply inspected, keeping the other branch
  (`sumL`, `sumR`). Requests pin nothing.

`fill` puts a term in the hole, `fillD` a typing. `path` records the pinned
keys; `Fresh` asks that no case key repeats an enclosing pinned key, and
`OK` that case keys are declared pure and requests effectful.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- A typed mixed prefix from the root `Δ` to a hole at `Γ`. -/
inductive MixedPrefix (Φ : Type) [HasTy Φ (Ty α)] (Δ : BoundCtx (Ty α) d) (C : Ty α) :
    {n : Nat} → BoundCtx (Ty α) n → Type where
  | root : MixedPrefix Φ Δ C Δ
  | left {n : Nat} {Γ : BoundCtx (Ty α) n} (P : MixedPrefix Φ Δ C Γ) (f : Φ)
      (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {A B : Ty α}
      (htrg : instrTrg (τ := Ty α) f = .coprod A B) (R : Tm Empty Φ (n + 1))
      (dR : Derivation Φ Γ₀ (Γ.snoc B) R C) : MixedPrefix Φ Δ C (Γ.snoc A)
  | right {n : Nat} {Γ : BoundCtx (Ty α) n} (P : MixedPrefix Φ Δ C Γ) (f : Φ)
      (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {A B : Ty α}
      (htrg : instrTrg (τ := Ty α) f = .coprod A B) (L : Tm Empty Φ (n + 1))
      (dL : Derivation Φ Γ₀ (Γ.snoc A) L C) : MixedPrefix Φ Δ C (Γ.snoc B)
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} (P : MixedPrefix Φ Δ C Γ) (g : Φ)
      (a : Symbol Γ (instrSrc (τ := Ty α) g)) : MixedPrefix Φ Δ C (Γ.snoc (instrTrg (τ := Ty α) g))
  | pair {n : Nat} {Γ : BoundCtx (Ty α) n} (P : MixedPrefix Φ Δ C Γ) (g : Φ)
      (a : Symbol Γ (instrSrc (τ := Ty α) g)) {A B : Ty α}
      (htrg : instrTrg (τ := Ty α) g = .product A B) : MixedPrefix Φ Δ C ((Γ.snoc A).snoc B)
  | sumL {n : Nat} {Γ : BoundCtx (Ty α) n} (P : MixedPrefix Φ Δ C Γ) (g : Φ)
      (a : Symbol Γ (instrSrc (τ := Ty α) g)) {A B : Ty α}
      (htrg : instrTrg (τ := Ty α) g = .coprod A B) (R : Tm Empty Φ (n + 1))
      (dR : Derivation Φ Γ₀ (Γ.snoc B) R C) : MixedPrefix Φ Δ C (Γ.snoc A)
  | sumR {n : Nat} {Γ : BoundCtx (Ty α) n} (P : MixedPrefix Φ Δ C Γ) (g : Φ)
      (a : Symbol Γ (instrSrc (τ := Ty α) g)) {A B : Ty α}
      (htrg : instrTrg (τ := Ty α) g = .coprod A B) (L : Tm Empty Φ (n + 1))
      (dL : Derivation Φ Γ₀ (Γ.snoc A) L C) : MixedPrefix Φ Δ C (Γ.snoc B)

namespace MixedPrefix

/-- The whole program with `t` in the hole. -/
def fill : {n : Nat} → {Γ : BoundCtx (Ty α) n} → MixedPrefix Φ Δ C Γ → Tm Empty Φ n → Tm Empty Φ d
  | _, _, .root, t => t
  | _, _, .left P f arg _ R _, t => P.fill (.case (.op f arg.term) t R)
  | _, _, .right P f arg _ L _, t => P.fill (.case (.op f arg.term) L t)
  | _, _, .req P g a, t => P.fill (.let₁ (.op g a.term) t)
  | _, _, .pair P g a _, t => P.fill (.let₂ (.op g a.term) t)
  | _, _, .sumL P g a _ R _, t => P.fill (.case (.op g a.term) t R)
  | _, _, .sumR P g a _ L _, t => P.fill (.case (.op g a.term) L t)

/-- The typing of the whole program from a typing of the hole. -/
def fillD : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (P : MixedPrefix Φ Δ C Γ) → {t : Tm Empty Φ n} →
    Derivation Φ Γ₀ Γ t C → Derivation Φ Γ₀ Δ (P.fill t) C
  | _, _, .root, _, e => e
  | _, _, .left P _ arg htrg _ dR, _, e => P.fillD (.case (opDerivation htrg arg.derivation) e dR)
  | _, _, .right P _ arg htrg _ dL, _, e => P.fillD (.case (opDerivation htrg arg.derivation) dL e)
  | _, _, .req P g a, _, e => P.fillD (.let₁ (.op (f := g) a.derivation) e)
  | _, _, .pair P _ a htrg, _, e => P.fillD (.let₂ (opDerivation htrg a.derivation) e)
  | _, _, .sumL P _ a htrg _ dR, _, e => P.fillD (.case (opDerivation htrg a.derivation) e dR)
  | _, _, .sumR P _ a htrg _ dL, _, e => P.fillD (.case (opDerivation htrg a.derivation) dL e)

/-- The pinned keys of the prefix. -/
def path : {n : Nat} → {Γ : BoundCtx (Ty α) n} → MixedPrefix Φ Δ C Γ → TreePath Φ Γ
  | _, _, .root => .root
  | _, _, .left P f arg htrg _ _ => P.path.left f arg htrg
  | _, _, .right P f arg htrg _ _ => P.path.right f arg htrg
  | _, _, .req P g _ => P.path.req (instrTrg (τ := Ty α) g)
  | _, _, .pair P _ _ (A := A) (B := B) _ => (P.path.req A).req B
  | _, _, .sumL P _ _ (A := A) _ _ _ => P.path.req A
  | _, _, .sumR P _ _ (B := B) _ _ _ => P.path.req B

/-- No case key repeats a pinned key of an enclosing case. -/
def Fresh : {n : Nat} → {Γ : BoundCtx (Ty α) n} → MixedPrefix Φ Δ C Γ → Prop
  | _, _, .root => True
  | _, _, .left P f arg _ _ _ => (⟨f, arg⟩ : Query Φ _) ∉ P.path.keys ∧ P.Fresh
  | _, _, .right P f arg _ _ _ => (⟨f, arg⟩ : Query Φ _) ∉ P.path.keys ∧ P.Fresh
  | _, _, .req P _ _ => P.Fresh
  | _, _, .pair P _ _ _ => P.Fresh
  | _, _, .sumL P _ _ _ _ _ => P.Fresh
  | _, _, .sumR P _ _ _ _ _ => P.Fresh

/-- Case keys are declared pure and requests are effectful. -/
def OK (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → MixedPrefix Φ Δ C Γ → Prop
  | _, _, .root => True
  | _, _, .left P f _ _ _ _ => IsPure pe f ∧ P.OK pe
  | _, _, .right P f _ _ _ _ => IsPure pe f ∧ P.OK pe
  | _, _, .req P g _ => ¬ IsPure pe g ∧ P.OK pe
  | _, _, .pair P g _ _ => ¬ IsPure pe g ∧ P.OK pe
  | _, _, .sumL P g _ _ _ _ => ¬ IsPure pe g ∧ P.OK pe
  | _, _, .sumR P g _ _ _ _ => ¬ IsPure pe g ∧ P.OK pe

end MixedPrefix

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
