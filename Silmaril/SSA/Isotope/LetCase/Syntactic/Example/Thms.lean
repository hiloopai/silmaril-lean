module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Example.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Example

/-! # Regression: a strict refinement in the native LetCase syntactic category

For the LetCase coin theory `caseFlip` (`inl () ⊑ flip ()`, closed under
substitution), the native syntactic homs `x : unit ⊢ inl ()` and
`x : unit ⊢ flip ()` satisfy:

- `inl_le_flip`: `inl () ≤ flip ()` (a primitive step);
- `not_flip_le_inl`: the converse fails.

The converse is refuted with #7961's direct LetCase refinement soundness
(`LetCase.Semantics.Categorical.denote_le_of_refinement`) in the Kleisli
`SetM` coin model, which separates here. LetCase coherence there comes from
`Embedded.denote_derivation`. So the native order is not discrete for a
nonempty theory.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.CoinExample

open CategoryTheory

theorem caseFlip_substClosed : SubstClosed false caseFlip := caseFlip_substClosed_proof

theorem inl_le_flip : (order false caseFlip U V2).le inlHom flipHom := inl_le_flip_proof

theorem not_flip_le_inl : ¬ (order false caseFlip U V2).le flipHom inlHom := not_flip_le_inl_proof

end Silmaril.Isotope.LetCase.Syntactic.CoinExample
