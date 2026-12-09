module

public import Silmaril.Proofs.Computability.CounterMachine.Two.Macros.Basic

public section

namespace Silmaril.Proofs.Computability.CounterMachine.Two.Macros

open Silmaril.Computability.CounterMachine.Two
open Silmaril.Computability.CounterMachine.Two.Macros

variable {Q : Type} {m : Machine Q} {d : Nat}

/-! ## Division with remainder

A round removes `d` units from counter `a`. Running out part way through a round leaves
the fragment at `stop r`, where `r` is how far the round got: the remainder is held in
the control state, not in a counter. -/

/-- Whatever the round state, finding counter `a` empty leaves at the matching `stop`. -/
theorem divMod_step_stop (l : DivMod m d) {r : Nat} (hr : r < d) (b : Nat) :
    m.step ⟨l.test r, 0, b⟩ = some ⟨l.stop r, 0, b⟩ := by
  rcases Nat.lt_or_ge (r + 1) d with h | h
  · simp [Machine.step, l.test_spec r h]
  · simp [Machine.step, l.test_last r (by omega)]

/-- A round that runs out of units: from `test r` with `r + a < d` the fragment removes
the `a` units it has and stops with remainder `r + a`. -/
theorem divMod_round_stop (l : DivMod m d) :
    ∀ a r b, r + a < d →
      m.runFrom (a + 1) ⟨l.test r, a, b⟩ = some ⟨l.stop (r + a), 0, b⟩ := by
  intro a
  induction a with
  | zero =>
    intro r b h
    rw [runFrom_one]
    simpa using divMod_step_stop l (by omega) b
  | succ a ih =>
    intro r b h
    have hstep : m.step ⟨l.test r, a + 1, b⟩ = some ⟨l.test (r + 1), a, b⟩ := by
      simp [Machine.step, l.test_spec r (by omega)]
    have hindex : r + (a + 1) = r + 1 + a := by omega
    rw [hindex, show a + 1 + 1 = 1 + (a + 1) from by omega]
    refine runFrom_trans ?_ (ih (r + 1) b (by omega))
    rw [runFrom_one]
    exact hstep

/-- A round that completes: from `test r`, with `g` units still owed by this round and
at least that many available, the fragment reaches `tick`. -/
theorem divMod_round_tick (l : DivMod m d) :
    ∀ g r a b, g + r = d → 0 < g → g ≤ a →
      m.runFrom g ⟨l.test r, a, b⟩ = some ⟨l.tick, a - g, b⟩ := by
  intro g
  induction g with
  | zero => intro _ _ _ _ hpos _; exact absurd hpos (by omega)
  | succ g ih =>
    intro r a b hsum _ hle
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      rw [show 0 + 1 = 1 from rfl, runFrom_one]
      simp [Machine.step, l.test_last r (by omega)]
    · have hstep : m.step ⟨l.test r, c + 1, b⟩ = some ⟨l.test (r + 1), c, b⟩ := by
        simp [Machine.step, l.test_spec r (by omega)]
      have hrest := ih (r + 1) c b (by omega) hg (by omega)
      have hvalue : c + 1 - (g + 1) = c - g := by omega
      rw [hvalue, show g + 1 = 1 + g from by omega]
      refine runFrom_trans ?_ hrest
      rw [runFrom_one]
      exact hstep

/-- `DivMod m d` divides counter `a` by the fixed positive `d` in exactly
`divModCost d a` instructions: the quotient is added to counter `b`, counter `a` is
left empty, and the exit state names the remainder. -/
theorem divMod_runs (l : DivMod m d) (hd : 0 < d) :
    ∀ a b, m.runFrom (divModCost d a) ⟨l.test 0, a, b⟩
      = some ⟨l.stop (a % d), 0, b + a / d⟩ := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro b
    rcases Nat.lt_or_ge a d with hlt | hge
    · have hdiv : a / d = 0 := Nat.div_eq_of_lt hlt
      have hmod : a % d = a := Nat.mod_eq_of_lt hlt
      have hcost : divModCost d a = a + 1 := by simp [divModCost, hdiv, hmod]
      rw [hcost, hmod, hdiv]
      simpa using divMod_round_stop l a 0 b (by omega)
    · obtain ⟨c, rfl⟩ : ∃ c, a = c + d := ⟨a - d, by omega⟩
      have hdiv : (c + d) / d = c / d + 1 := Nat.add_div_right c hd
      have hmod : (c + d) % d = c % d := Nat.add_mod_right c d
      have hround := divMod_round_tick l d 0 (c + d) b (by omega) hd (by omega)
      have hsub : c + d - d = c := by omega
      rw [hsub] at hround
      have htick : m.step ⟨l.tick, c, b⟩ = some ⟨l.test 0, c, b + 1⟩ := by
        simp [Machine.step, l.tick_spec]
      have hrest := ih c (by omega) (b + 1)
      have hquotient : b + 1 + c / d = b + (c / d + 1) := by omega
      rw [hquotient] at hrest
      have hcost : divModCost d (c + d) = d + (1 + divModCost d c) := by
        simp only [divModCost, hdiv, hmod, Nat.succ_mul]
        omega
      rw [hcost, hdiv, hmod]
      refine runFrom_trans hround (runFrom_trans ?_ hrest)
      rw [runFrom_one]
      exact htick

end Silmaril.Proofs.Computability.CounterMachine.Two.Macros
