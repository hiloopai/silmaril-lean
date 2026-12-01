module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Named.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Defs

/-! # Named relations at any purity test

`NamedValidAt pe` is the existing repaired named LetIter validity at purity
test `pe`, applied to the embedded derivations. `AmbientAt pe` compares the
closings (`Stop.Named.closeTm`) by repaired LetCase equality at `pe` at the
full closed context. With the all-effectful test `false` they are the
existing `Stop.Named.NamedValid` and `Stop.Named.Ambient`.

`Separated ρ` says the atom slots of a code-model environment carry pairwise
distinct codes. Reflection needs equal runs only at such environments.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Syntactic (RepairedNamedLocallySmallValidity)
open LetIter.Semantics.Categorical.Syntactic.NamedContext (freeSlots prepend)

universe w

variable {ν : Type w} [DecidableEq ν] {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Named categorical validity at purity test `pe`. -/
def NamedValidAt (pe : ε) {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {t u : Tm ν Φ n} {A : Ty α} (d : Derivation Φ Γ β t A) (e : Derivation Φ Γ β u A) : Prop :=
  RepairedNamedLocallySmallValidity pe (Morphism.CaseIter.derivation d)
    (Morphism.CaseIter.derivation e)

/-- Repaired LetCase equality at `pe` of the closings at the full closed context. -/
def AmbientAt (pe : ε) (Γ : Ctx ν (Ty α)) {n : Nat} (β : BoundCtx (Ty α) n) (t u : Tm ν Φ n)
    (A : Ty α) : Prop :=
  AbortEquiv pe Γ₀ (prepend (freeSlots Γ) β) (Named.closeTm Γ t) (Named.closeTm Γ u) A

/-- The atom slots of an environment carry pairwise distinct codes. Slots of
other types are unconstrained. -/
def Separated {n : Nat} {Γ : BoundCtx (Ty α) n}
    (ρ : Isotope.Semantics.BoundEnv (CVal α Φ) Γ) : Prop :=
  ∀ (i j : Fin n) (a b : α) (hi : Γ.get i = .base a) (hj : Γ.get j = .base b),
    (cast (congrArg (CVal α Φ) hi) (ρ i) : Code Φ) = cast (congrArg (CVal α Φ) hj) (ρ j) →
      i = j

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
