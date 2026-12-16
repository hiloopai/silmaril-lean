module

public import Silmaril.SSA.ExecutionComparison.Choice.Thms

/-!
# Ranking the unbounded initial choice

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/syntax.md` §3.10 and
`equations.md` §4.6. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.LawsAudit.Countdown

open ExecutionComparison.Choice

/-- Back edges, with the next entry on the left. At `none` actually
inhale a count. At `some n` take the pure countdown's recursive branch. -/
def edge (w : W) : Option Count → Option Count → Prop
  | some n, none => M.Exits (choose ()) w ∅ n w
  | some m, some n => pred n = .inr m
  | none, _ => False

end SSA.LawsAudit.Countdown
