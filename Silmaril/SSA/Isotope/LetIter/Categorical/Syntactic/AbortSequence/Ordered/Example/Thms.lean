module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Ordered.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.SetModel.Defs
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Ordered.Example

/-! # Regression: a strict refinement in the syntactic ordered model

For the coin theory `flipRel` (`inl () ⊑ flip ()`, closed under substitution),
the repaired syntactic model ordered by `repairedOrder false flipRel` has:

- `inl_le_flip`: `inl ()` below `flip ()`, since the model satisfies its
  primitive theory;
- `not_flip_le_inl`: the converse fails. By reflection it would give a
  refinement derivation `flip () ⊑ inl ()`, whose soundness in the Kleisli
  `SetM` model (`Ordered.orderedValidity_of_refinement`) contradicts
  `SetModel.flip_not_le`.

So the order on the free model is not discrete for a nonempty theory.
-/

public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic.OrderedExample

open CategoryTheory
open Silmaril.Isotope.LetIter.LocallyNameless (Derivation)
open LetIter.Semantics.Categorical.Ordered.SetModel

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty Empty))
local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit

theorem flipRel_substClosed : SubstClosed false flipRel := flipRel_substClosed_proof

theorem inl_le_flip (dInl : Derivation Coin Γ₀ .nil (.inl .unit) C2)
    (dFlip : Derivation Coin Γ₀ .nil (.op .flip .unit) C2) :
    (repairedOrder false flipRel _ _).le (repairedDenoteInSyntax false dInl)
      (repairedDenoteInSyntax false dFlip) :=
  inl_le_flip_proof dInl dFlip

theorem not_flip_le_inl (dInl : Derivation Coin Γ₀ .nil (.inl .unit) C2)
    (dFlip : Derivation Coin Γ₀ .nil (.op .flip .unit) C2) :
    ¬ (repairedOrder false flipRel _ _).le (repairedDenoteInSyntax false dFlip)
      (repairedDenoteInSyntax false dInl) :=
  not_flip_le_inl_proof dInl dFlip

end Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic.OrderedExample
