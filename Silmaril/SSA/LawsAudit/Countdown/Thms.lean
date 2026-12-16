module

public import Silmaril.SSA.LawsAudit.Countdown.Defs
import Silmaril.Proofs.SSA.LawsAudit.Countdown.Thms

/-!
# A well-founded countdown with no natural variant

New results for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§3.10 and `equations.md` §4.6. The witness calculation follows Silmaril's
`ExecutionComparison.Choice`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LawsAudit.Countdown

open Nom SepAlg Machine ExecutionComparison.Choice

/-- Every natural number can occur on the first back edge on the same heap. -/
theorem first (w : W) (n : Count) : edge w (some n) none :=
  Proofs.first w n

/-- All back-edge chains terminate, even from the entry before the choice. -/
theorem wellFounded (w : W) : WellFounded (edge w) :=
  Proofs.wellFounded w

/-- There is no natural-valued strictly decreasing variant on these entries. -/
theorem no_nat_rank (w : W) :
    ¬ ∃ f : Option Count → ℕ, ∀ x y, edge w x y → f x < f y :=
  Proofs.no_nat_rank w

end SSA.LawsAudit.Countdown
