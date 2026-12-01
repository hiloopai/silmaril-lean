module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General

/-! # Declared-pure results generated from atoms, unit and products

`PureProduct pe` requires every declared-pure result type to be generated
from atoms, unit and products. It covers both earlier fragments: unit results
(`pureProduct_of_unit`) and atom results (`pureProduct_of_atomic`). It also
allows them to be mixed in one signature, with product results such as
`atom × (unit × atom)`.

- Symbolic values: an atom leaf of a declared-pure call is
  `Free.app f hf prod a p x`, tagged by the operator, the typed projection path
  `p` and the symbolic argument. Its term projects the call along `p` with
  nested `let₂`. Unit components carry no leaf.
- Native replay (`pair_split`, `call_equiv`): a pure product equals the pair
  of its projections. So a declared-pure call equals the assembly of its
  projected leaves, by letBeta on pure terms, unit eta, product eta and
  product beta.
- Code model: a declared-pure call returns, deterministically and never as a
  request, the product whose atom at path `p` is `Code.app f (pathTag p x)`.
  Atom results keep the code `Code.app f x`.

With the empty free context, repaired equality at `pe` is the unchanged
`Stop.Pure.ValidAt pe` at every bound context (`abortEquiv_iff_validAt`). The
named ambient form also holds (`namedValidAt_iff_ambientAt`). Sum and empty
results are not covered.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Product

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt PureUnit)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {n : Nat} {A : Ty α}

theorem pureProduct_of_atomic (hpa : PureAtomic (α := α) (Φ := Φ) pe) :
    PureProduct (α := α) (Φ := Φ) pe :=
  SplitProofs.pureProduct_of_atomic hpa

theorem pureProduct_of_unit (hpu : PureUnit (α := α) (Φ := Φ) pe) :
    PureProduct (α := α) (Φ := Φ) pe :=
  SplitProofs.pureProduct_of_unit hpu

/-- A pure product natively equals the pair of its projections. -/
theorem pair_split {Δ : BoundCtx (Ty α) n} {B : Ty α} {t : Tm Empty Φ n} (hp : Pure pe t)
    (ht : HasType Φ Γ₀ Δ t (.product A B)) :
    Equiv pe Γ₀ Δ t (.pair (.let₂ t (.bv 1)) (.let₂ t (.bv 0))) (.product A B) :=
  SplitProofs.pair_split hp ht

/-- A declared-pure call natively equals its symbolic assembly. -/
theorem call_equiv {Δ : BoundCtx (Ty α) n} (f : Φ) (hf : IsPure pe f)
    (prod : ProdTy (instrTrg (τ := Ty α) f)) (x : Free Φ pe Δ (instrSrc (τ := Ty α) f)) :
    Equiv pe Γ₀ Δ (.op f x.term) (Free.call f hf prod x).term (instrTrg (τ := Ty α) f) :=
  SplitProofs.call_equiv f hf prod x (PureAtomProofs.free_pure x) (PureAtomProofs.free_typed x)

/-- Repaired LetCase with product-generated declared-pure results is sound and
complete at every bound context. -/
theorem abortEquiv_iff_validAt (hpp : PureProduct (α := α) (Φ := Φ) pe)
    {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Φ n}
    (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A) :
    AbortEquiv pe Γ₀ Γ t u A ↔ ValidAt pe d e :=
  MixedProofs.abortEquiv_iff_validAt_general hpp d e

universe w

/-- Named validity at `pe` is the ambient relation at `pe`. -/
theorem namedValidAt_iff_ambientAt (hpp : PureProduct (α := α) (Φ := Φ) pe)
    {ν : Type w} [DecidableEq ν] {Γ : Ctx ν (Ty α)} {β : BoundCtx (Ty α) n} {t u : Tm ν Φ n}
    (d : Derivation Φ Γ β t A) (e : Derivation Φ Γ β u A) :
    NamedValidAt pe d e ↔ AmbientAt pe Γ β t u A :=
  MixedProofs.namedValidAt_iff_ambientAt hpp d e

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Product
