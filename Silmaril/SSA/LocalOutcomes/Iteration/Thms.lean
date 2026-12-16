module

public import Silmaril.SSA.LocalOutcomes.Composition.Thms
public import Silmaril.SSA.Krishnaswami.Run.IterAgree.Thms
import Silmaril.Proofs.SSA.LocalOutcomes.Iteration

/- New proofs for Neel Krishnaswami’s ssa-v2, §§6.4–6.5 of lab-assertions-theory.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine
open scoped Pointwise

universe u

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Locality of iteration. The invariant need only be preserved on
back edges. There is no variant or termination premise. -/
theorem local_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)} {sc sQ sQI : Finset 𝔸}
    (hs : FunSupports (↑sc : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (ht : ∀ x, M.Triple (c x) {p | (x, p) ∈ I} (sumPost Q I))
    (hc : ∀ x, Local M (c x) {p | (x, p) ∈ I}) (x : X) :
    Local M (Tree.dagger c x) {p | (x, p) ∈ I} :=
  Proofs.local_dagger hE hI hW hs hQ hQI ht hc x

end SSA.LocalOutcomes
