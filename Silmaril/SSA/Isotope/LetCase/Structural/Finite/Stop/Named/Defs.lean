module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.NamedValidity.Defs

/-! # Repaired LetCase in a named free context

`NamedValid` is the existing named categorical validity of LetIter, applied to
the embedded LetCase derivations. Its models are typing coherent for the name
type and see every slot of the free context, including anonymous and shadowed
slots that no name reaches.

`closeTm` moves the slots of the free context behind the bound context,
exactly as the LetIter closing does. `Ambient` compares closings by the
existing repaired LetCase relation at the full closed context. It is a
separate relation; native `AbortEquiv` at the named context is unchanged.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Named

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Syntactic (RepairedNamedLocallySmallValidity)
open LetIter.Semantics.Categorical.Syntactic.NamedContext
  (lookupSlot freeIndex boundIndex freeSlots prepend)
open scoped LetSeq.StraightLine.Structural

universe w

variable {ν : Type w} [DecidableEq ν] {α Φ : Type} [HasTy Φ (Ty α)]

/-- Replace each visible name by its slot behind the bound indices. Unbound
names are outside the typed domain. -/
def closeTm (Γ : Ctx ν (Ty α)) : {n : Nat} → Tm ν Φ n → Tm Empty Φ (Γ.length + n)
  | n, .fv x => match lookupSlot x Γ with
    | none => .unit
    | some i => .bv (freeIndex i n)
  | _, .bv i => .bv (boundIndex Γ.length i)
  | _, .op f a => .op f (closeTm Γ a)
  | _, .let₁ a b => .let₁ (closeTm Γ a) (closeTm Γ b)
  | _, .unit => .unit
  | _, .pair a b => .pair (closeTm Γ a) (closeTm Γ b)
  | _, .let₂ a b => .let₂ (closeTm Γ a) (closeTm Γ b)
  | _, .inl a => .inl (closeTm Γ a)
  | _, .inr a => .inr (closeTm Γ a)
  | _, .case e l r => .case (closeTm Γ e) (closeTm Γ l) (closeTm Γ r)
  | _, .abort a => .abort (closeTm Γ a)

/-- Named categorical validity of LetCase: the repaired named LetIter validity
of the embedded derivations, with every primitive effectful. -/
def NamedValid {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm ν Φ n}
    {A : Ty α} (d : Derivation Φ Γ β t A) (e : Derivation Φ Γ β u A) : Prop :=
  RepairedNamedLocallySmallValidity false (Morphism.CaseIter.derivation d)
    (Morphism.CaseIter.derivation e)

/-- Repaired LetCase equality of the closings at the full closed context,
hidden slots included. -/
def Ambient (Γ : Ctx ν (Ty α)) {n : Nat} (β : BoundCtx (Ty α) n) (t u : Tm ν Φ n)
    (A : Ty α) : Prop :=
  AbortEquiv false Γ₀ (prepend (freeSlots Γ) β) (closeTm Γ t) (closeTm Γ u) A

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Named
