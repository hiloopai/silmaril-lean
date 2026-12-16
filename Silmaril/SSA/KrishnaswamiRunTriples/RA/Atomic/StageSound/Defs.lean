module

public import Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageSound.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.RA.SafetyXRun.Thms
public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageSound.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV
open _root_.SSA.RAV.Atomic.Counting

open _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}
  {happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v}
  {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}

/-! ## On runs -/

/-- The postcondition of the pool of the stage, for the postcondition `𝒬` of the main thread: the
main thread has a part `pm`, a memory and cells, whose erasure is in `𝒬` with the result, for
which the view is current, and whose memory is a part of the memory of the pool. -/
def plusW {X Fml : Type} [Nominal 𝔸 Fml] (𝒬 : Set (X × Part 𝔸 (StW 𝔸 Fam) Fml)) :
    Set (X × RA.View 𝔸 × Mem 𝔸) :=
  {y | ∃ pm : APart 𝔸 Fam Fml, (y.1, (erasure 𝔸 Fam).eraseP pm) ∈ 𝒬 ∧ CurC y.2.1 pm.1 ∧
    Sub pm.1.1 y.2.2}

end RAV.Atomic

end SSA.Designated
