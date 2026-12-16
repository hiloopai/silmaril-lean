module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Principal

/-!
# Excluding a live principal stop

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.12 (O2),
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Reorder

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- With the empty stop post, (R-f) already implies (R-s). This uses the
quantification over all named observers and the admissibility of a tokenless
start. It puts no constraint on stops of children. -/
theorem no_principal_stop (hw : NomSepAlg.W1 𝔸 W)
    (hs : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (dom : Domain M sem (fun _ => ∅) D c p) : Stops M sem (fun _ => ∅) D c p :=
  Proofs.principal hw hs dom

end SSA.Refinement.Reorder
