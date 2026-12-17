module

public import Silmaril.SSA.RunEffects.DetClosure.Basic.Thms
public import Silmaril.SSA.RunEffects.DetLoop.Thms
import Silmaril.Proofs.SSA.RunEffects.DetClosure.Model

/-!
# Determinacy closure on the standard SC heap

Neel Krishnaswami proposes the least predicate (F) in *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.13 at `4bbdd91b`.
Silmaril's equivalence proof, 17 December 2026.
See `docs/ssa/ssa-v2/determinacy-closure.md`.
-/

public section

namespace SSA.RunEffects.DetClosure

open Nom SepAlg Designated Designated.Ref Designated.SC.Std
open scoped ProdAlg

variable {N W : Type} [DecidableEq N] [Infinite N] {S : Sig} {B : S.BaseDes} {H : S.ThrDes}
  [NomSepAlg N W] {I : Model N B W} {T : ThrModel I.toInterpretation H}
  {X : Type} [Nominal N X] {D : Finset N}

/-- Krishnaswami's two laws suffice even if the comparison reservation omits
names of the part in a bind or of the initial state of a loop. -/
theorem single_closed (seq : SSA.SC.DetSeq T) (loop : SSA.SC.DetLoop T) :
    Closed I.Mt T.sem (Pool.DetR I.Mt T.sem) :=
  Proofs.single_closed seq loop

/-- At any model satisfying the two laws, every composite bound gives one deterministic
base-tree witness, and conversely. The witnesses may have private names. -/
theorem iff_single (seq : SSA.SC.DetSeq T) (loop : SSA.SC.DetLoop T)
    {c : T.Tr X} {p : Part N W T.Fml} :
    DetR I.Mt T.sem D c p ↔ Pool.DetR I.Mt T.sem D c p :=
  iff_single_of_closed (single_closed seq loop)

/-- Equivalence at every part and public reservation of the standard SC heap. -/
theorem standard_iff {c : (thr N).Tr X} {p : Part N (Heap N) (thr N).Fml} :
    DetR (model N).Mt (thr N).sem D c p ↔ Pool.DetR (model N).Mt (thr N).sem D c p :=
  iff_single DetSeq.standard DetLoop.standard

end SSA.RunEffects.DetClosure
