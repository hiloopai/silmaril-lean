module

public import Silmaril.Computability.BusyBeaver.Thms

public section

namespace Silmaril.Computability.BusyBeaver.Proofs

variable {Q Γ : Type} [Inhabited Γ] {m : Machine Q Γ}

/-- Increasing coordinates point towards the selected side. -/
@[expose] def oriented (side : Turing.Dir) (position : Int) : Int :=
  match side with
  | .left => -position
  | .right => position

private def agree (side : Turing.Dir) (origin : Int) (a b : Config Q Γ) : Prop :=
  a.state = b.state ∧ ∀ i : Int, 0 ≤ oriented side (a.head + i - origin) →
    a.tape.nth i = b.tape.nth i

private theorem step_agree {side : Turing.Dir} {origin : Int} {a b next : Config Q Γ}
    (h : agree side origin a b) (onSide : 0 ≤ oriented side (a.head - origin))
    (ha : m.step a = some next) :
    ∃ next', m.step b = some next' ∧ agree side origin next next' := by
  have hRead : a.tape.head = b.tape.head := by simpa using h.2 0 (by simpa using onSide)
  have hTable : m.transition a.state a.tape.head = m.transition b.state b.tape.head := by
    rw [h.1, hRead]
  unfold Machine.step at ha ⊢
  rw [← hTable]
  cases hInst : m.transition a.state a.tape.head with
  | none => simp [hInst] at ha
  | some inst =>
    rw [hInst] at ha
    have hNext := Option.some.inj ha
    subst next
    refine ⟨_, rfl, rfl, fun i hi => ?_⟩
    cases hd : inst.move with
    | left =>
      simp only [hd, Turing.Tape.move_left_nth, Turing.Tape.write_nth] at hi ⊢
      rw [h.2 (i - 1) (by rwa [show a.head + (i - 1) = a.head - 1 + i by omega])]
    | right =>
      simp only [hd, Turing.Tape.move_right_nth, Turing.Tape.write_nth] at hi ⊢
      rw [h.2 (i + 1) (by rwa [show a.head + (i + 1) = a.head + 1 + i by omega])]

private theorem run_agree {side : Turing.Dir} {origin : Int} {a b last : Config Q Γ} {n : Nat}
    (h : agree side origin a b) (finish : m.runFrom n a = some last)
    (onSide : ∀ i < n, ∀ c, m.runFrom i a = some c → 0 ≤ oriented side (c.head - origin)) :
    ∃ last', m.runFrom n b = some last' ∧ agree side origin last last' := by
  induction n generalizing last with
  | zero =>
    have hLast := Option.some.inj finish
    subst last
    exact ⟨b, rfl, h⟩
  | succ n ih =>
    rw [m.runFrom_succ_last] at finish
    cases hr : m.runFrom n a with
    | none => simp [hr] at finish
    | some c =>
      obtain ⟨c', hc', hagree⟩ := ih hr (fun i hi => onSide i (Nat.lt_succ_of_lt hi))
      obtain ⟨last', hstep, hlast⟩ := step_agree hagree (onSide n (Nat.lt_succ_self _) c hr)
        (by simpa [hr] using finish)
      exact ⟨last', by simpa [m.runFrom_succ_last, hc'] using hstep, hlast⟩

/-- A segment that stays on one side of its start can repeat when it ends on that side
with the same state and the same tape on the forward ray relative to its new head. -/
theorem no_haltTime_of_ray_cycle [Inhabited Q] {side : Turing.Dir} {before period : Nat}
    {start last : Config Q Γ}
    (reach : m.runFrom before Machine.initial = some start) (positive : 0 < period)
    (finish : m.runFrom period start = some last)
    (onSide : ∀ i < period, ∀ c, m.runFrom i start = some c →
      0 ≤ oriented side (c.head - start.head))
    (drift : 0 ≤ oriented side (last.head - start.head)) (state : start.state = last.state)
    (ray : ∀ i : Int, 0 ≤ oriented side i → start.tape.nth i = last.tape.nth i)
    {n : Nat} : n ∉ m.haltTime := by
  have repeatSegment {c : Config Q Γ} (h : agree side start.head start c) :
      ∃ c', m.runFrom period c = some c' ∧ agree side start.head start c' := by
    obtain ⟨c', hc', hlast⟩ := run_agree h finish onSide
    refine ⟨c', hc', state.trans hlast.1, fun i hi => ?_⟩
    have hi' : 0 ≤ oriented side i := by
      cases side <;> simp only [oriented] at hi ⊢ <;> omega
    rw [ray i hi']
    apply hlast.2
    cases side <;> simp only [oriented] at hi' drift ⊢ <;> omega
  have live (k : Nat) : ∃ c, m.runFrom (before + k * period) Machine.initial = some c ∧
      agree side start.head start c := by
    induction k with
    | zero => exact ⟨start, by simpa only [Nat.zero_mul, Nat.add_zero], rfl, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨c, hc, hagree⟩ := ih
      obtain ⟨c', hc', hagree'⟩ := repeatSegment hagree
      refine ⟨c', ?_, hagree'⟩
      rw [Nat.succ_mul, ← Nat.add_assoc, m.runFrom_add, hc]
      exact hc'
  intro hn
  have hNone := ((m.firstHaltFrom_iff_first_none _ _).1 ((m.mem_haltTime_iff n).1 hn)).1
  have hle : n ≤ before + n * period := by
    calc
      n = n * 1 := (Nat.mul_one _).symm
      _ ≤ n * period := Nat.mul_le_mul_left _ positive
      _ ≤ before + n * period := Nat.le_add_left _ _
  obtain ⟨c, hc, _⟩ := live n
  rw [m.runFrom_none_of_le hle hNone] at hc
  contradiction

/-- Starting from blank, every nonblank cell after `n` successful steps is within
relative distance `n` of the head. -/
theorem runFrom_blank_outside [Inhabited Q] {n : Nat} {c : Config Q Γ}
    (h : m.runFrom n Machine.initial = some c) (i : Int)
    (hi : i < -(n : Int) ∨ (n : Int) < i) : c.tape.nth i = default := by
  induction n generalizing c i with
  | zero =>
    have hc := Option.some.inj h
    subst c
    cases i with
    | ofNat j => cases j <;> rfl
    | negSucc _ => rfl
  | succ n ih =>
    rw [m.runFrom_succ_last] at h
    cases hp : m.runFrom n Machine.initial with
    | none => simp [hp] at h
    | some prev =>
      simp only [hp, Option.bind] at h
      rw [Machine.step] at h
      cases ht : m.transition prev.state prev.tape.head with
      | none => simp [ht] at h
      | some inst =>
        rw [ht] at h
        have hc := Option.some.inj h
        subst c
        cases hd : inst.move with
        | left =>
          simp only [hd, Turing.Tape.move_left_nth, Turing.Tape.write_nth, ite_eq_right (show i - 1 ≠ 0 by omega)]
          exact ih hp (i - 1) (by omega)
        | right =>
          simp only [hd, Turing.Tape.move_right_nth, Turing.Tape.write_nth, ite_eq_right (show i + 1 ≠ 0 by omega)]
          exact ih hp (i + 1) (by omega)

/-- A finite table with all entries defined cannot halt. -/
theorem no_haltTime_of_total [Inhabited Q] (h : ∀ q a, (m.transition q a).isSome = true)
    {n : Nat} : n ∉ m.haltTime := by
  intro hn
  cases n with
  | zero => exact (m.mem_haltTime_iff 0).1 hn
  | succ n =>
    obtain ⟨last, _, stop⟩ := (m.mem_haltTime_iff (n + 1)).1 hn
    have ht := h last.state last.tape.head
    simp only [Machine.step, Option.map_eq_none_iff] at stop
    simp [stop] at ht

end Silmaril.Computability.BusyBeaver.Proofs
