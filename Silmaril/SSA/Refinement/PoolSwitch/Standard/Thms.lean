module

public import Silmaril.SSA.KrishnaswamiPoolLawsR.Std.LeTEqR.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Std.Stuck.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqTEqPoolR.Thms

/-!
# Which equations hold in the standard model?

Silmaril combines Neel Krishnaswami's P7, fresh-lock example and N1
from *ssa-v2*, `notes/concurrent/refinement.md` §4.14.
-/

@[expose] public section

namespace SSA.Designated.Ref.PoolSwitch

open _root_.SSA.Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
  {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- Region and label equations that hold semantically, regardless of derivability. -/
def equations (E : EqSem T) : Set (CEqJ T) := {j | j.Holds E}

/-- Forget stuckness for all equation judgements. This direction does not need (I0). -/
theorem equations_poolR_subset (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    equations (EqSem.poolR T hE hI hW1 hL) ⊆ equations (EqSem.pool T hE hI hW1 hL) := by
  rintro (_ | _) h
  · exact ceqReg_pool_of_poolR hE hI hW1 hL h
  · exact fun γ e q hq D hD hp => PoolRelR.poolRel (h γ e q hq D hD hp)

open SC.Std
open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)

/-- Type equality implies run equality. A fresh-lock choice separates the converse. -/
theorem teq_ssubset_poolR : equations (teqEq 𝔸) ⊂ equations (poolEqR 𝔸) :=
  ⟨fun _ h => CEqJ.holds_poolR_of_teq equivariantD16 noInventD16 Heap.w1 not_blocked localActD16 h,
   fun h => lockL_le_poolR_not_teq.2
     (h (a := .reg ltyTop (CTm.choice lockL lockLR) lockLR .top) lockL_le_poolR)⟩

/-- Run equality implies four-clause equality. The half-share equation N1 separates the converse. -/
theorem poolR_ssubset_pool : equations (poolEqR 𝔸) ⊂ equations (poolEq 𝔸) :=
  ⟨equations_poolR_subset equivariantD16 noInventD16 Heap.w1 localActD16,
   fun h => n1_not_leR (h (a := .reg n1Ty (CTm.choice n1L n1R) n1R n1Pre) n1_le)⟩

end SSA.Designated.Ref.PoolSwitch
