module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffStd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Closed.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- The postcondition of the main thread of a closed program: at the exit `x` its part, with the
token `o` at some lockset, is in `Q` at `x`. -/
def exitPost {A : S.Ty} (Q : CAssn T [A]) (o : Obs) : Set (I.ty A × Part 𝔸 W T.Fml) :=
  {y | ∃ O' : Finset ℕ,
    ((y.2, o.set O') : LPart 𝔸 W T.Fml) ∈ Q.sat ((PUnit.unit, y.1) : I.env [A])}

/-- The postcondition of the main thread is equivariant. -/
theorem supports_exitPost {A : S.Ty} (Q : CAssn T [A]) (o : Obs) :
    Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (exitPost Q o) :=
  supports_set fun π _ _ ⟨O', hy⟩ => ⟨O', Q.smul_mem π _ _ hy⟩

/-- The postcondition of the main thread of a closed program in the total mode: at the exit `x` its
part, with no token, is in `Q` at `x`. -/
def exitPostT {A : S.Ty} (Q : CAssn T [A]) : Set (I.ty A × Part 𝔸 W T.Fml) :=
  {y | ((y.2, Obs.none) : LPart 𝔸 W T.Fml) ∈ Q.sat ((PUnit.unit, y.1) : I.env [A])}

end Ref

end SSA.Designated
