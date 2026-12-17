module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSafe.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqLawSatRuns.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Conc.EqUnifRuns.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms
import Silmaril.Proofs.SSA.KrishnaswamiJudgRuns.Conc.ValidLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSafeRuns.lean
   Revision 49fd2e6a887431e970d0ac7d1bf321a7ff42da72.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-judg-runs.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- The equality in which two trees are equal at a part if both are valid on runs at it. -/
def _root_.SSA.SC.EqSemRuns.ofValid (T : ThrModel I.toInterpretation 𝒩) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    EqSemRuns T where
  Rel Q Sp D c c' p := Pool.ValidRuns I.Mt T.sem Q Sp D c p ∧ Pool.ValidRuns I.Mt T.sem Q Sp D c' p
  safe h := h.1
  refl _ _ _ h := ⟨h, h⟩
  symm h := ⟨h.2, h.1⟩
  trans h h' := ⟨h.1, h'.2⟩
  bind := by exact JudgRunsProofs.bind hE hI hW1 hL
  dagger := by exact JudgRunsProofs.dagger hE hI hW1 hL
  fork _ _ _ hs hs' _ _ := ⟨hs, hs'⟩
  frame _ _ h hj := ⟨h.1.frame hW1 T.sem_smul hj, h.2.frame hW1 T.sem_smul hj⟩
  forget := by exact JudgRunsProofs.forget hE hW1

end SSA.Designated.Ref

namespace SSA.Designated.SC.EqSemRuns
export _root_.SSA.SC.EqSemRuns (ofValid)
end SSA.Designated.SC.EqSemRuns
