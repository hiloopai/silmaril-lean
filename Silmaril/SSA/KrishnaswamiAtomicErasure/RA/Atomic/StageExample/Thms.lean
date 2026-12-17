module

public import Silmaril.SSA.KrishnaswamiRunOrder.RA.Atomic.StageExample.Thms
public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.StageEraseRun.Thms
import Silmaril.Proofs.SSA.KrishnaswamiAtomicErasure.RA.Atomic.StageExample

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageExample.lean
   Revision 689b6d0ecb6b53ec173fd19382d91d3a749f3f63. See docs/ssa/ssa-v2/krishnaswami-atomic-erasure.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RunOrder.RAV.Atomic

open _root_.SSA.RAV _root_.SSA.RAV.Atomic _root_.SSA.RAV.Atomic.Counting
open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.RAV.Atomic
open _root_.SSA.RunOrder.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

noncomputable section

/-- **The closed statement on runs, at the program**: every hypothesis of
`CDerOn.run_triple_inst` holds.  The precondition is the empty heap; the frame is any memory. -/
theorem casOnce_run :
    RPoolTripleV (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))))
      ((over 𝔸).upPre {emp}) (plusW (exitQ postC (Obs.obs ⊤ ∅))) :=
  proof_casOnce_run

/-- What the triple with the postcondition `postC` says of the runs, for any pool and any machine
with views on the memories: from any memory `m` and at any view `V`, no run of the RA pool
faults, and a run that exits returns `ιr ()` or `ιl 1`. -/
theorem returns_of_triple {S₀ : ActSig.{0}} [∀ k, Nominal 𝔸 (S₀.Arg k)]
    [∀ k, Nominal 𝔸 (S₀.Ret k)] {MR : Machine 𝔸 (S₀.withView 𝔸) (Mem 𝔸)}
    {σ : St 𝔸 S₀ (Val 𝔸 ⊕ PUnit)}
    (ht : RPoolTripleV MR σ ((over 𝔸).upPre {emp}) (plusW (exitQ postC (Obs.obs ⊤ ∅))))
    (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults MR (σ, Views.init V) m ∧
      ∀ B (x : Val 𝔸 ⊕ PUnit) V' m', RPoolExitsV MR (σ, Views.init V) m B x V' m' →
        x = Sum.inr PUnit.unit ∨ x = Sum.inl (Val.num 1) :=
  proof_returns_of_triple ht m V

/-- What `casOnce_run` says of the runs.  From any memory `m` and at any view `V`, no run of the
RA pool on the machine of the stage from the program faults, and a run that exits returns
`ιr ()` or `ιl 1`. -/
theorem casOnce_returns (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (machW 𝔸 (Counting.IFam 𝔸))
        (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den
          (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))), Views.init V) m ∧
      ∀ B (x : Val 𝔸 ⊕ PUnit) V' m', RPoolExitsV (machW 𝔸 (Counting.IFam 𝔸))
        (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den
          (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))), Views.init V) m B x V' m' →
        x = Sum.inr PUnit.unit ∨ x = Sum.inl (Val.num 1) :=
  returns_of_triple casOnce_run m V

/-! ## The erasure of the program, on the machine with no ghost step -/

/-- **The closed statement on runs, at the erasure of the program** (`CDerOn.run_triple_er_inst`,
`RA/Atomic/StageEraseRun.lean`): the program without its two annotations, as a tree over the
actions of the stage alone, has the triple on `Atomic.mach 𝔸`, the machine of the stage with no
ghost step. -/
theorem casOnce_er_run :
    RPoolTripleV (SSA.RAV.Atomic.mach 𝔸)
      (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
        ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))))
      ((over 𝔸).upPre {emp}) (plusW (exitQ postC (Obs.obs ⊤ ∅))) :=
  proof_casOnce_er_run

/-- What `casOnce_er_run` says of the runs.  From any memory `m` and at any view `V`, no run of
the RA pool on the machine of the stage, which has no ghost step, from the erasure of the program
faults, and a run that exits returns `ιr ()` or `ιl 1`. -/
theorem casOnce_er_returns (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (SSA.RAV.Atomic.mach 𝔸)
        (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
          ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))),
          Views.init V) m ∧
      ∀ B (x : Val 𝔸 ⊕ PUnit) V' m', RPoolExitsV (SSA.RAV.Atomic.mach 𝔸)
        (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
          ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))),
          Views.init V) m B x V' m' →
        x = Sum.inr PUnit.unit ∨ x = Sum.inl (Val.num 1) :=
  returns_of_triple casOnce_er_run m V

end

end RunOrder.RAV.Atomic

end SSA
