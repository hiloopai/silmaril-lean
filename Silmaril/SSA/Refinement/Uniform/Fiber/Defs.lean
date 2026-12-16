module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnif2.Thms

/-!
# Names over a fixed image and part

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W F X Z : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 F] [Nominal 𝔸 X] [Nominal 𝔸 Z]

/-- Hold the image and owned part fixed, varying the original state
over entries allowed by the invariant. -/
def fiber (J : Set (X × Part 𝔸 W F)) (τ : X → Z) (z : Z) (p : Part 𝔸 W F) : Set X :=
  {x | (x, p) ∈ J ∧ τ x = z}

/-- All names in the fiber fit in some finite set. The set need not
be known to either program and may depend on the image and part. -/
def BoundedNames (J : Set (X × Part 𝔸 W F)) (τ : X → Z) : Prop :=
  ∀ z p, ∃ B : Finset 𝔸, ∀ x ∈ fiber J τ z p, supp x ⊆ B

def FiniteFibers (J : Set (X × Part 𝔸 W F)) (τ : X → Z) : Prop :=
  ∀ z p, (fiber J τ z p).Finite

end SSA.Refinement.Uniform
