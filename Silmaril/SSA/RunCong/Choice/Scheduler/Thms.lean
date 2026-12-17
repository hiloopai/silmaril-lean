module

public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.SafeDChoice.Thms
import Silmaril.Proofs.SSA.RunCong.Choice.Scheduler

/-!
Branch validity for the designated state-preserving choice.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 8,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. Silmaril extension, 17 December 2026.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

namespace Machine.Sched

variable (𝒮 : M.Sched)

/-- Run validity of both branches implies run validity of the choice, for any indexed posts. -/
theorem validRuns_choice
    (h : ValidRuns M sem Q Sp D c p) (h' : ValidRuns M sem Q Sp D c' p) :
    ValidRuns M sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) p :=
  RunChoice.validRuns_choice 𝒮 h h'

/-- Either outcome reaches exactly the branch start, even with nonmonotone posts. -/
theorem validRuns_of_choice
    (h : ValidRuns M sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) p) :
    ValidRuns M sem Q Sp D c p ∧ ValidRuns M sem Q Sp D c' p :=
  RunChoice.validRuns_of_choice 𝒮 h

/-- No frame, nonblocking, or monotonicity assumption is needed on either side. -/
theorem validRuns_choice_iff :
    ValidRuns M sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) p ↔
      ValidRuns M sem Q Sp D c p ∧ ValidRuns M sem Q Sp D c' p :=
  ⟨𝒮.validRuns_of_choice, fun h => 𝒮.validRuns_choice h.1 h.2⟩

end Machine.Sched
end SSA
