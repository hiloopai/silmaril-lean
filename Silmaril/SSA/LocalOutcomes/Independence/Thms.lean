module

public import Silmaril.SSA.LocalOutcomes.Composition.Thms
import Silmaril.Proofs.SSA.LocalOutcomes.Independence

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

/-- Semantic M8 for independently owned, local prefixes. Progress
is needed only on each owned state. The common continuation is arbitrary
(even faulting) apart from finite support. -/
theorem commute (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c : Tree S.R X} {d : Tree S.R Y} {r : X → Y → Tree S.R Z} {P Q : Set W}
    {s t a : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c) (ht : Supports (↑t : Set 𝔸) d)
    (hr : FunSupports (↑a : Set 𝔸) (fun z : X × Y => r z.1 z.2))
    (hc : Local M c P) (hd : Local M d Q)
    (nc : ∀ p ∈ P, M.Diverges c p ∨ ∃ o, M.ExitsTo c p o)
    (nd : ∀ q ∈ Q, M.Diverges d q ∨ ∃ o, M.ExitsTo d q o) :
    M.Agree (c.bind fun x => d.bind fun y => r x y)
      (d.bind fun y => c.bind fun x => r x y) (star P Q) :=
  Proofs.commute hE hI hW hs ht hr hc hd nc nd

end SSA.LocalOutcomes
