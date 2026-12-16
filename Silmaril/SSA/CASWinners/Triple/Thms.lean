module

public import Silmaril.SSA.CASWinners.Ownership.Defs

import Silmaril.Proofs.SSA.CASWinners.Triple

public section
namespace SSA.CASWinners

open Nom RAV RAV.Atomic SepAlg
open scoped ProdAlg
variable {A Fam Fml : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]
    {sem : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
    {Q : Fam} {J : VAssn A Fam Fml} {q : ℚ} {l : A} {s : Finset A}

/-- The single CAS returns success with the token, or a zero mismatch
with the token and J. Exclusivity is unnecessary for this triple. -/
theorem unlock_triple (L : LockFam sem app Q J) (mono : sem.Mono) (known : l ∈ s) :
    Protocols.ATriple sem app s (vstar (atTok Fml q l Q) J)
      (opA Fml (.inr .cas) (l, .num 1, .num 0))
      fun b => vstar (atTok Fml q l Q) fun V =>
        {p | (b = Sum.inr PUnit.unit ∧ p = emp) ∨ (b = Sum.inl (.num 0) ∧ p ∈ J V)} :=
  Proofs.unlock_triple L mono known

/-- Any model triple for the returning CAS must admit a zero mismatch
at each input holding, even for exclusive J. This inverts the safety
clause and does not assert reachability of that reply. -/
theorem triple_admits_miss (L : LockFam sem app Q J)
    {B : Val A ⊕ PUnit.{1} → VAssn A Fam Fml}
    (tr : Protocols.ATriple sem app s (vstar (atTok Fml q l Q) J)
      (opA Fml (.inr .cas) (l, .num 1, .num 0)) B)
    {V : RA.View A} {p : APart A Fam Fml} (pre : p ∈ vstar (atTok Fml q l Q) J V) :
    p ∈ B (.inl (.num 0)) V :=
  Proofs.triple_admits_miss L tr pre

end SSA.CASWinners
