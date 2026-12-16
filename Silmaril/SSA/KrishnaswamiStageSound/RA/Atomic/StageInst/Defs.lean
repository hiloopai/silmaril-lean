module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Inst.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageSafety.Thms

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

/-! ## The meaning over states -/

/-- The part of the states with the one cell `c ↦ v` of the heap: no cell of an atomic location
and no token. -/
noncomputable def ptW (c : 𝔸) (v : Val 𝔸) : Part 𝔸 (StW 𝔸 (Counting.IFam 𝔸)) (Counting.IFml 𝔸) :=
  ((Heap.single c v, (emp : FMap 𝔸 (ACell (Counting.IFam 𝔸)))), emp)

/-- The part of the states with the one cell `c` of an atomic location at `k`: no heap and no
token. -/
noncomputable def cellW (k : 𝔸) (c : ACell (Counting.IFam 𝔸)) : Part 𝔸 (StW 𝔸 (Counting.IFam 𝔸)) (Counting.IFml 𝔸) :=
  (((emp : Heap 𝔸), FMap.single k c), emp)

theorem smul_ptW (π : FinPerm 𝔸) (c : 𝔸) (v : Val 𝔸) : π • ptW c v = ptW (π c) (π • v) := by
  simp only [ptW, Prod.smul_mk, Heap.smul_single]
  rfl

theorem smul_cellW (π : FinPerm 𝔸) (k : 𝔸) (c : ACell (Counting.IFam 𝔸)) :
    π • cellW k c = cellW (π k) (π • c) := by
  simp only [cellW, Prod.smul_mk, FMap.smul_single]
  rfl

/-- **The meaning of the formulas of the instance, over the states of the stage.**  A part has a
heap, cells of atomic locations and tokens; no view and no history. -/
noncomputable def isemW : Counting.IFml 𝔸 → Set (Part 𝔸 (StW 𝔸 (Counting.IFam 𝔸)) (Counting.IFml 𝔸))
  | .bit c => {p | ∃ b : Val 𝔸, (b = Val.num 0 ∨ b = Val.num 1) ∧ p = ptW c b}
  | .pts c v => {p | p = ptW c v}
  | .emp => {p | p = emp}
  | .bot => ∅
  | .tok q k Q => {p | ∃ c : ACell (Counting.IFam 𝔸), c.q = q ∧ c.fam = Q ∧ p = cellW k c}
  | .star A B => SepAlg.star (isemW A) (isemW B)

end Atomic

end RAV

end SSA.Designated
