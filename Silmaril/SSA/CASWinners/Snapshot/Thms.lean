module

public import Silmaril.SSA.CASWinners.Ownership.Thms

import Silmaril.Proofs.SSA.CASWinners.Snapshot

public section
namespace SSA.CASWinners

open Nom RAV RAV.Atomic SepAlg CASOutcomes
open scoped ProdAlg
variable {A Fam Fml : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]
    {sem : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml} {l c : A}

/-- Even a whole token beside exclusive bit ownership and G6 does not
exclude a stuttering miss at a stale view. The acquiring view forces success.
The stale ownership assignment is a snapshot, with no claim of reachability. -/
theorem exclusive_snapshot (S : FlipSem sem app) (sep : l ≠ c) :
    ∃ V U m₀ m, Step l (.num 0) (.num 1) V m₀ (.inr .unit) U m ∧ V.ts l < U.ts l ∧
      Owns sem app (S.fam c) (bitAt Fam Fml c) 1 l V m ∧
      Step l (.num 1) (.num 0) V m (.inl (.num 0)) V m ∧
      (∃ W m', Step l (.num 1) (.num 0) V m (.inr .unit) W m') ∧
      MustWrite l (.num 1) (.num 0) U m :=
  Proofs.exclusive_snapshot S sep

end SSA.CASWinners
