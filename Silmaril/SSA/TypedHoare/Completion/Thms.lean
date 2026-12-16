module

public import Silmaril.SSA.Krishnaswami.Run.Support.Thms
import Silmaril.Proofs.SSA.TypedHoare.Completion

/-! # Completing a reachable prefix in Neel Krishnaswami's nominal machine -/

public section

namespace Silmaril.SSA.TypedHoare.Completion

open _root_.SSA SSA.Nom SSA.Machine

universe u

variable {A : Type*} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  [Nominal A X] {M : Machine A S W} {c d : Tree S.R X} {w v : W} {s : Finset A}

/-- Finite support persists at each step. No uniform bound on names
shown by the machine and no restriction on invention is required. -/
theorem after (hs : Supports (↑s : Set A) c) (hf : ¬ M.Faults c w)
    (hb : ¬ M.Blocked c w) (hn : ¬ M.Diverges c w) (hr : M.Reaches c w d v) :
    ∃ B x w', M.Exits d v B x w' :=
  Proofs.after hs hf hb hn hr

end Silmaril.SSA.TypedHoare.Completion
