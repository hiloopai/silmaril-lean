module

public import Silmaril.SSA.SSAClosure.Examples.Defs

/-! Unboundedly many nested closures in a program with three code sites. -/

public section

namespace SSA.Closure.Examples.Proofs

private def up (saved depth : Nat) : Call schema machine.ground :=
  resume (chain saved depth) ()

private def down (saved depth todo : Nat) : Call schema machine.ground :=
  .enter grow () (todo, chain saved depth)

private theorem start (saved n : Nat) :
    program.main.eval machine (((), saved), n) = {Sum.inr (down saved 0 n)} := by
  rfl'

private theorem grow_zero (saved n : Nat) :
    program.next machine (down saved n 0) = {Sum.inr (up saved n)} := by
  rfl'

private theorem grow_succ (saved n m : Nat) :
    program.next machine (down saved n (m + 1)) = {Sum.inr (down saved (n + 1) m)} := by
  rfl'

private theorem last (saved : Nat) :
    program.next machine (up saved 0) = {Sum.inl saved} := by
  rfl'

private theorem unwrap (saved n : Nat) :
    program.next machine (up saved (n + 1)) = {Sum.inr (up saved n)} := by
  cases n <;> rfl'

private theorem runs {c : Call schema machine.ground} {v : machine.val num} :
    program.Runs machine c v ↔ Sum.inl v ∈ program.next machine c ∨
      ∃ c', Sum.inr c' ∈ program.next machine c ∧ program.Runs machine c' v := by
  constructor
  · intro h
    cases h with
    | ret h => exact .inl h
    | tail h r => exact .inr ⟨_, h, r⟩
  · rintro (h | ⟨_, h, r⟩)
    · exact .ret h
    · exact .tail h r

private theorem runs_up (s n : Nat) (v : machine.val num) :
    program.Runs machine (up s n) v ↔ v = s := by
  induction n with
  | zero =>
    rw [runs, last]
    constructor
    · rintro (h | ⟨_, h, _⟩)
      · exact Sum.inl.inj h
      · cases h
    · exact fun h => .inl (congrArg Sum.inl h)
  | succ n ih => rw [runs, unwrap]; simp [ih]

private theorem runs_down (s n m : Nat) (v : machine.val num) :
    program.Runs machine (down s n m) v ↔ v = s := by
  induction m generalizing n with
  | zero => rw [runs, grow_zero]; simp [runs_up]
  | succ m ih => rw [runs, grow_succ]; simp [ih]

theorem saved_value (s n : Nat) : program.results machine (((), s), n) = {s} := by
  ext v
  unfold Program.results
  erw [start s n]
  simp
  exact runs_down s 0 n v

end SSA.Closure.Examples.Proofs
