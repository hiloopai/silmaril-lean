module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Example

/-! # Halting requests stay observable -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example

open LocallyNameless (AbortEquiv HasType)
open Reply (Γ₀)
open scoped LetSeq.StraightLine.Structural

/-- Direct and sequenced empty elimination of the same halting request are
related by the repaired equations. -/
theorem halt_sequenced (bit : Bool) :
    AbortEquiv false (Γ₀ (α := Empty)) .nil (halt bit) (haltSequenced bit) (.unit : Types) :=
  AbortEquiv.sequence (.op .unit)

/-- After a halting request, every continuation has the same class. -/
theorem halt_continuation (bit : Bool) :
    AbortEquiv false (Γ₀ (α := Empty)) .nil
      (.let₁ (.op (Op.stop bit) .unit) (.inl .unit) : Term Op 0)
      (.let₁ (.op (Op.stop bit) .unit) (.inr .unit)) (.coprod .unit .unit : Types) :=
  .let₁ (LocallyNameless.Refinement.refl (.op (f := Op.stop bit) .unit))
    (.equiv (empty_continuation (β := .nil) (.inl .unit) (.inr .unit)))

/-- The two halting requests are distinguished: neither is erased. -/
theorem halt_ne : ¬ AbortEquiv false (Γ₀ (α := Empty)) .nil (halt true) (halt false) (.unit : Types) :=
  ExampleProofs.halt_ne

/-- Hence the compatible Freyd class separates them. -/
theorem halt_not_valid : ¬ Reply.Valid (haltDerivation true) (haltDerivation false) :=
  fun h => halt_ne ((abortEquiv_iff_valid _ _).mpr h)

/-- Replies of the atom signature are atom-free; its argument is an atom. -/
theorem atomReplies : RepliesAtomFree Unit AtomOp :=
  ExampleProofs.atomReplies

theorem twoAtoms_atomic : Atomic twoAtoms :=
  ExampleProofs.twoAtoms_atomic

/-- Using two different atom variables is not equal, though both atoms have the
same sort: the variables are not identified. -/
theorem use_ne :
    ¬ AbortEquiv false (Ctx.nil : Ctx Empty (Ty Unit)) twoAtoms (useSlot 1) (useSlot 0)
      (.unit : Ty Unit) :=
  ExampleProofs.use_ne

theorem use_not_valid : ¬ Reply.Valid (useDerivation 1) (useDerivation 0) :=
  fun h => use_ne ((abortEquiv_iff_valid_layered atomReplies (.atomic twoAtoms_atomic) _ _).mpr h)

theorem oneAtom_atomic : Atomic oneAtom :=
  ExampleProofs.oneAtom_atomic

/-- Consuming the atom replied by `fresh` differs from consuming the input
atom. The reply type is an atom, so the fresh atom is observed. -/
theorem consume_ne :
    ¬ AbortEquiv false (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom consumeReply consumeInput
      (.unit : Ty Unit) :=
  ExampleProofs.consume_ne

theorem consume_not_valid : ¬ Reply.Valid consumeReplyDerivation consumeInputDerivation :=
  fun h => consume_ne ((abortEquiv_iff_valid_of_layered (.atomic oneAtom_atomic) _ _).mpr h)

/-- Consuming the first and the second atom of a pair slot differ. The
context is not layered. -/
theorem consume_components_ne :
    ¬ AbortEquiv false (Ctx.nil : Ctx Empty (Ty Unit)) pairAtoms (consumeComponent 1)
      (consumeComponent 0) (.unit : Ty Unit) :=
  ExampleProofs.consume_components_ne

theorem consume_components_not_valid :
    ¬ Reply.Valid (consumeComponentDerivation 1) (consumeComponentDerivation 0) :=
  fun h => consume_components_ne ((abortEquiv_iff_valid_general _ _).mpr h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example
