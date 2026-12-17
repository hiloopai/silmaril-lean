module

public import Silmaril.SSA.Krishnaswami.Par.ActsLoop.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostMoves.Thms

/-!
# Loop conversions on an owned footprint

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/ghost.md`, case (c),
lines 319–331 at `40205948d21147ae5b2b42aff969102051e0c930`.
These are new sufficient conditions for the order on runs.
See `NOTICES/KrishnaswamiSSA` for source and third-party credits.
-/

@[expose] public section

universe u
namespace SSA.LoopConversion

open Nom SepAlg

variable {A W X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  (M : Machine A S W) [Nominal A X]

/-- A local action that binds no names and makes no additional frame fit.
Locality supplies the other direction. Contents of the part may change. -/
structure StableAct (a : S.Act) : Prop where
  localAct : M.LocalAct a
  preserves : ∀ {w O B b w'}, M.step a w = some O → Res.mk B (b, w') ∈ O →
    B ⊆ supp (b, w') → B = ∅ ∧ ∀ g, (∃ v, Join w' g v) → ∃ v, Join w g v

/-- A model tree using only stable actions, safe from its own part alone. -/
def Confined (c : Tree S.R X) (w : W) : Prop :=
  Machine.Acts (StableAct M) c ∧ ¬ M.Faults c w

end SSA.LoopConversion
