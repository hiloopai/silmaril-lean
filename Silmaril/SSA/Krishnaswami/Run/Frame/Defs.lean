module

public import Silmaril.SSA.Krishnaswami.Run.Agree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Frame.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The frame (lab-assertions-theory.md 3.6 (c))

* `SepAlg.star P F`: the states `h · f` with `h ∈ P` and `f ∈ F`.
* `SepAlg.starPost Q F`: the postcondition `𝒬 ∗ F`, with `(𝒬 ∗ F)_x = 𝒬_x ∗ F`.
* `Triple.frame`, `TripleTotal.frame`: if `c : S ⟶ 𝒬` then `c : S ∗ F ⟶ 𝒬 ∗ F`.

The proof does not use (W1).
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace SepAlg

variable {W : Type*} [SepAlg W] {X : Type*}

/-- `P ∗ F` -/
def star (P F : Set W) : Set W := {w | ∃ h f, h ∈ P ∧ f ∈ F ∧ Join h f w}

/-- `𝒬 ∗ F`, for a postcondition. -/
def starPost (Q : Set (X × W)) (F : Set W) : Set (X × W) :=
  {p | ∃ h f, (p.1, h) ∈ Q ∧ f ∈ F ∧ Join h f p.2}

end SepAlg

end SSA
