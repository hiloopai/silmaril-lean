module

public import Silmaril.SSA.LocalOutcomes.Framing.Thms
import Silmaril.Proofs.SSA.FootprintCompleteness.Cancellation

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Machine LocalOutcomes

universe u

variable {N : Type*} [DecidableEq N] [Infinite N] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal N (S.Arg k)] [∀ k, Nominal N (S.Ret k)] [NomSepAlg N W] [Nominal N X]
  {M : Machine N S W} {c d : Tree S.R X} {p g k w v : W}

/-- For two local computations, equality at any one compatible extension
is equivalent to equality at any other. This includes the empty frame,
empty exit sets and possible divergence. -/
theorem frame_iff (hW : NomSepAlg.W1 N W)
    (hc : LocalAt M c p) (hd : LocalAt M d p) (hw : Join p g w) (hv : Join p k v) :
    M.out c w = M.out d w ↔ M.out c v = M.out d v :=
  Proofs.frame_iff hW hc hd hw hv

end SSA.FootprintCompleteness
