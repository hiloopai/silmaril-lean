module

public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyRel.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.RA.WorldExit.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.Closed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyXRun.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]

section Interp

variable {I : Interpretation 𝔸 𝒟 W} {Mem₀ Mem : Type} [NomSepAlg 𝔸 Mem₀] [NomSepAlg 𝔸 Mem]
  {T : ThrModel I 𝒩}

/-- The postcondition of the main thread of a closed program, over an interpretation: at the exit
`x` its part, with the token `o` at some lockset, is in `Q` at `x`. -/
def exitQ {A : S.Ty} (Q : CAssn T [A]) (o : Obs) : Set (I.ty A × Part 𝔸 W T.Fml) :=
  {y | ∃ O' : Finset ℕ,
    ((y.2, o.set O') : LPart 𝔸 W T.Fml) ∈ Q.sat ((PUnit.unit, y.1) : I.env [A])}

end Interp

end Ref

end SSA.Designated
