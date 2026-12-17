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

/-- A flip can return only one of its two declared outcomes, with the initial part. -/
theorem validRuns_flip (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    ValidRuns M sem (fun _ => {v : S.R 𝒮.ch × Part 𝔸 W Fml |
      (v.1 = 𝒮.l ∨ v.1 = 𝒮.r) ∧ v.2 = p}) Sp D (Tree.thrF (Tree.op 𝒮.ch)) p :=
  RunChoice.validRuns_flip 𝒮 Sp D p

end Machine.Sched

namespace Pool

variable (𝒮 : M.Sched) {a a' : Tree (thrSigF 𝔸 Fml S).R X}

/-- Scheduler choice is monotone in both arguments, for any indexed stop post. -/
theorem LeR.choice_runs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hl : LeR M sem Sp D c a p) (hr : LeR M sem Sp D c' a' p) :
    LeR M sem Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c'))
      (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick a a')) p :=
  RunChoice.choice_runs 𝒮 hW hM hE hI hsem hl hr

/-- Scheduler choice preserves mutual run refinement. -/
theorem EquivR.choice_runs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hl : EquivR M sem Sp D c a p) (hr : EquivR M sem Sp D c' a' p) :
    EquivR M sem Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c'))
      (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick a a')) p :=
  ⟨LeR.choice_runs 𝒮 hW hM hE hI hsem hl.1 hr.1,
    LeR.choice_runs 𝒮 hW hM hE hI hsem hl.2 hr.2⟩

end Pool
end SSA
