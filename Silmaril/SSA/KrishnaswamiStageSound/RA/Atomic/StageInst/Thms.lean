module

public import Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageInst.Part1.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStageSound.RA.Atomic.StageInst.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageInst.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV
open _root_.SSA.RAV.Atomic.Counting

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **Each formula of a family at a value is precise.**  It is `bit c`, `c ↦ v`, `emp` or `⊥`. -/
theorem iapp_precise (Q : Counting.IFam 𝔸) (u : Val 𝔸) : Precise (isemW (𝔸 := 𝔸)) (Counting.iapp Q u) :=
  proof_iapp_precise Q u

/-! ## The meaning in RA is the meaning over states, read through the erasure -/

/-- The erasure of a part is the heap cell `c ↦ v` exactly if it is one history at `c` whose last
entry has the value `v`. -/
theorem eraseP_eq_ptW {r : APart 𝔸 (Counting.IFam 𝔸) (Counting.IFml 𝔸)} {c : 𝔸} {v : Val 𝔸} :
    (erasure 𝔸 (Counting.IFam 𝔸)).eraseP r = ptW c v ↔
      ∃ h : Hist 𝔸, h.lastVal = v ∧ r = hpt (Counting.IFam 𝔸) (Counting.IFml 𝔸) c h :=
  proof_eraseP_eq_ptW

/-- `l ↦ v` in RA is the heap cell, read through the erasure. -/
theorem semUp_pts (c : 𝔸) (v : Val 𝔸) (V : RA.View 𝔸) (r : APart 𝔸 (Counting.IFam 𝔸) (Counting.IFml 𝔸)) :
    ((erasure 𝔸 (Counting.IFam 𝔸)).eraseP r = ptW c v ∧ CurC V r.1) ↔
      r ∈ ptsTo (Counting.IFam 𝔸) (Counting.IFml 𝔸) c v V :=
  proof_semUp_pts c v V r

/-- **The meaning of `Inst.lean` is the meaning over states, read through the erasure of the
stage**: a part is in `Counting.isem φ` at `V` exactly if its erasure is in `isemW φ` and `V` is current
for it. -/
theorem semUp_isemW : (erasure 𝔸 (Counting.IFam 𝔸)).semUp (isemW (𝔸 := 𝔸)) = Counting.isem :=
  proof_semUp_isemW

end Atomic

end RAV

end SSA.Designated
