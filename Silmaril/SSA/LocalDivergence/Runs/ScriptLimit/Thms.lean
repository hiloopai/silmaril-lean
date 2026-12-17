module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Reply

/-!
# Feedback from scripts of projected rounds

Independent work on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (T5),
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ScriptLimit

open Nom Pool SepAlg
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

variable {v : Site E X} {w : Query v Z}

/-- The original body square provides one coherent target play of
the entire test, including any part of the test beyond the cut. -/
theorem Query.reply (sq : Square (poolEqRuns A) Q J J' sc c d τ)
    (e : Entry sc J d τ v) (offer : w.offered c τ) : Nonempty (Reply w d τ) :=
  Proofs.reply w sq e offer

end SSA.Designated.SC.Std.ScriptLimit
