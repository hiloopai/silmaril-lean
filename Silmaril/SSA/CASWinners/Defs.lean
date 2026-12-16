module

public import Silmaril.SSA.CASRetry.Thms

/-! Necessity of a write in Neel Krishnaswami’s *ssa-v2*,
`notes/concurrent/ra/cas.md` §§6 and 7.1. -/

@[expose] public section
namespace SSA.CASWinners

open RAV CASOutcomes
variable {A : Type}

/-- Every message of another value is strictly below the timestamp.
The machine additionally allows reading the last message at *any* view. -/
def Past (h : Hist A) (w : Val A) (n : ℕ) : Prop :=
  ∀ t e, h.msg t = some e → e.1 ≠ w → t < n

/-- There is a successful machine step and every machine reply is success.
This concerns an issued CAS, independently of scheduler progress. -/
def MustWrite [DecidableEq A] [Infinite A] (l : A) (w d : Val A)
    (V : RA.View A) (m : Mem A) : Prop :=
  (∃ U m', Step l w d V m (.inr .unit) U m') ∧
    ∀ b U m', Step l w d V m b U m' → b = .inr .unit

end SSA.CASWinners
