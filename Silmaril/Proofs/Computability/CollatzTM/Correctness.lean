module

public import Silmaril.Computability.CollatzTM.Defs
import Silmaril.Computability.BusyBeaver.Thms

namespace Silmaril.Computability.CollatzTM.Proofs

open BusyBeaver

private abbrev Shape := Int → Config State Symbol
private def marks (n : Nat) : List Symbol := List.replicate n .mark

private theorem marks_snoc (n : Nat) : marks (n + 1) = marks n ++ [.mark] := List.replicate_succ'

private theorem marks_add (m n : Nat) : marks (m + n) = marks m ++ marks n :=
  List.replicate_add m n Symbol.mark

-- Tape lists run outward from the head. The right list includes the scanned cell.
private abbrev layout (q : State) (l r : List Symbol) : Shape :=
  fun x => ⟨q, x, Turing.Tape.mk₂ l r⟩

private abbrev leftView (q : State) (l r : List Symbol) : Shape :=
  layout q l.tail (l.headI :: r)

private def Runs (a b : Shape) : Prop :=
  ∀ x, ∃ steps y, machine.runFrom steps (a x) = some (b y)

private theorem Runs.refl (a : Shape) : Runs a a := fun x => ⟨0, x, rfl⟩

private theorem Runs.trans {a b c : Shape} (hab : Runs a b) (hbc : Runs b c) : Runs a c := by
  intro x
  obtain ⟨i, y, hi⟩ := hab x
  obtain ⟨j, z, hj⟩ := hbc y
  exact ⟨i + j, z, by rw [machine.runFrom_add, hi]; exact hj⟩

local instance : Trans Runs Runs Runs where
  trans := Runs.trans

local infixr:45 " ⟶ " => Runs

private theorem layout_drop_blank (q : State) (l r : List Symbol) :
    layout q l (r ++ [.blank]) = layout q l r := by
  have h : Turing.ListBlank.mk (r ++ [.blank]) = Turing.ListBlank.mk r :=
    Quotient.sound' (Or.inr ⟨1, rfl⟩)
  funext x
  unfold layout Turing.Tape.mk₂
  rw [h]

private theorem goRight {q q' : State} {s w : Symbol} {l r : List Symbol}
    (h : machine.transition q s = some ⟨w, .right, q'⟩) :
    layout q l (s :: r) ⟶ layout q' (w :: l) r := by
  intro x
  refine ⟨1, x + 1, ?_⟩
  simp only [Machine.runFrom_succ, Machine.runFrom_zero, Machine.step, layout, Turing.Tape.mk₂,
    Turing.Tape.mk'_head, Turing.ListBlank.head_mk, List.headI_cons, h]
  rfl

private theorem goLeft {q q' : State} {s w : Symbol} {l r : List Symbol}
    (h : machine.transition q s = some ⟨w, .left, q'⟩) :
    layout q l (s :: r) ⟶ leftView q' l (w :: r) := by
  intro x
  refine ⟨1, x - 1, ?_⟩
  simp only [Machine.runFrom_succ, Machine.runFrom_zero, Machine.step, layout, Turing.Tape.mk₂,
    Turing.Tape.mk'_head, Turing.ListBlank.head_mk, List.headI_cons, h]
  rfl

private theorem scanRight (q : State) (h : machine.transition q .mark = some ⟨.mark, .right, q⟩)
    (n : Nat) (l r : List Symbol) : layout q l (marks n ++ r) ⟶ layout q (marks n ++ l) r := by
  induction n generalizing l with
  | zero => exact Runs.refl _
  | succ n ih =>
    refine Runs.trans (goRight (l := l) (r := marks n ++ r) h) ?_
    simpa only [marks_snoc, List.append_assoc, List.singleton_append] using ih (.mark :: l)

private theorem scanLeft (q : State) (h : machine.transition q .mark = some ⟨.mark, .left, q⟩)
    (n : Nat) (l r : List Symbol) : leftView q (marks n ++ l) r ⟶ leftView q l (marks n ++ r) := by
  induction n generalizing r with
  | zero => exact Runs.refl _
  | succ n ih =>
    refine Runs.trans (goLeft (l := marks n ++ l) (r := r) h) ?_
    simpa only [marks_snoc, List.append_assoc, List.singleton_append] using ih (.mark :: r)

-- Two marks preserve the even-scan state.
private theorem scanPairs (k : Nat) (l r : List Symbol) :
    layout .scanEven l (marks (2 * k) ++ r) ⟶ layout .scanEven (marks (2 * k) ++ l) r := by
  induction k generalizing l r with
  | zero => exact Runs.refl _
  | succ k ih =>
    rw [Nat.mul_succ, marks_add]
    calc
      layout .scanEven l ((marks (2 * k) ++ marks 2) ++ r) ⟶
          layout .scanEven (marks (2 * k) ++ l) (marks 2 ++ r) := by
        simpa only [List.append_assoc] using ih l (marks 2 ++ r)
      _ ⟶ layout .scanOdd (.mark :: (marks (2 * k) ++ l)) (.mark :: r) := goRight rfl
      _ ⟶ layout .scanEven (marks (2 * k) ++ marks 2 ++ l) r := by
        rw [← marks_add, Nat.add_comm (2 * k) 2, marks_add]
        exact goRight rfl

private theorem leftView_drop_blank (q : State) (l : List Symbol) :
    leftView q l [.blank] = leftView q l [] :=
  layout_drop_blank q l.tail [l.headI]

private theorem eraseLeft {q q' : State} {s : Symbol} {l : List Symbol}
    (h : machine.transition q s = some ⟨.blank, .left, q'⟩) :
    leftView q (s :: l) [] ⟶ leftView q' l [] := by
  rw [← leftView_drop_blank q' l]
  exact goLeft h

private theorem turnLeft {q q' : State} {l : List Symbol}
    (h : machine.transition q .blank = some ⟨.blank, .left, q'⟩) :
    layout q l [] ⟶ leftView q' l [] := by
  rw [← layout_drop_blank q l [], ← leftView_drop_blank q' l]
  exact goLeft h

-- A work phase begins on the last input mark, or on the boundary when the input is exhausted.
private abbrev work (q : State) (n out : Nat) : Shape :=
  leftView q (marks n ++ .boundary :: marks out) []

private theorem evenOne (n out : Nat) :
    work .eraseEvenFirst (n + 2) out ⟶ work .eraseEvenFirst n (out + 1) := by
  calc
    work .eraseEvenFirst (n + 2) out ⟶ work .eraseEvenSecond (n + 1) out := eraseLeft rfl
    _ ⟶ work .crossEvenInput n out := eraseLeft rfl
    _ ⟶ leftView .crossEvenInput (.boundary :: marks out) (marks n) :=
      by simpa only [List.append_nil] using scanLeft .crossEvenInput rfl n (.boundary :: marks out) []
    _ ⟶ leftView .appendEven (marks out) (.boundary :: marks n) := goLeft rfl
    _ ⟶ layout .appendEven [] (.blank :: (marks out ++ .boundary :: marks n)) :=
      by
        change _ ⟶ leftView .appendEven [] (marks out ++ .boundary :: marks n)
        simpa only [List.append_nil] using scanLeft .appendEven rfl out [] (.boundary :: marks n)
    _ ⟶ layout .returnEvenOutput [.mark] (marks out ++ .boundary :: marks n) := goRight rfl
    _ ⟶ layout .returnEvenOutput (marks (out + 1)) (.boundary :: marks n) := by
      rw [marks_snoc]
      exact scanRight .returnEvenOutput rfl out _ _
    _ ⟶ layout .returnEvenInput (.boundary :: marks (out + 1)) (marks n) := goRight rfl
    _ ⟶ layout .returnEvenInput (marks n ++ .boundary :: marks (out + 1)) [] :=
      by simpa only [List.append_nil] using scanRight .returnEvenInput rfl n (.boundary :: marks (out + 1)) []
    _ ⟶ work .eraseEvenFirst n (out + 1) := turnLeft rfl

private theorem oddOne (n out : Nat) :
    work .eraseOdd (n + 1) out ⟶ work .eraseOdd n (out + 3) := by
  calc
    work .eraseOdd (n + 1) out ⟶ work .crossOddInput n out := eraseLeft rfl
    _ ⟶ leftView .crossOddInput (.boundary :: marks out) (marks n) :=
      by simpa only [List.append_nil] using scanLeft .crossOddInput rfl n (.boundary :: marks out) []
    _ ⟶ leftView .appendOddFirst (marks out) (.boundary :: marks n) := goLeft rfl
    _ ⟶ layout .appendOddFirst [] (.blank :: (marks out ++ .boundary :: marks n)) :=
      by
        change _ ⟶ leftView .appendOddFirst [] (marks out ++ .boundary :: marks n)
        simpa only [List.append_nil] using scanLeft .appendOddFirst rfl out [] (.boundary :: marks n)
    _ ⟶ layout .appendOddSecond [] (.blank :: .mark :: (marks out ++ .boundary :: marks n)) :=
      goLeft rfl
    _ ⟶ layout .appendOddThird []
        (.blank :: (marks (out + 2) ++ .boundary :: marks n)) := goLeft rfl
    _ ⟶ layout .returnOddOutput [.mark] (marks (out + 2) ++ .boundary :: marks n) := goRight rfl
    _ ⟶ layout .returnOddOutput (marks (out + 3)) (.boundary :: marks n) := by
      rw [show out + 3 = (out + 2) + 1 by omega, marks_snoc (out + 2)]
      exact scanRight .returnOddOutput rfl (out + 2) _ _
    _ ⟶ layout .returnOddInput (.boundary :: marks (out + 3)) (marks n) := goRight rfl
    _ ⟶ layout .returnOddInput (marks n ++ .boundary :: marks (out + 3)) [] :=
      by simpa only [List.append_nil] using scanRight .returnOddInput rfl n (.boundary :: marks (out + 3)) []
    _ ⟶ work .eraseOdd n (out + 3) := turnLeft rfl

private theorem installBoundary (r : List Symbol) :
    layout .finish [] (.blank :: r) ⟶ layout .start [] (.boundary :: r) := by
  refine Runs.trans (goRight rfl) ?_
  show layout .rewind [.boundary] r ⟶ layout .start [] (.boundary :: r)
  cases r with
  | nil =>
    rw [← layout_drop_blank .rewind [.boundary] [], ← layout_drop_blank .start [] [.boundary]]
    exact goLeft rfl
  | cons s r => exact goLeft rfl

private theorem evenDone (out : Nat) : work .eraseEvenFirst 0 out ⟶ (inputAt · out) := by
  calc
    work .eraseEvenFirst 0 out ⟶ leftView .finish (marks out) [] := eraseLeft rfl
    _ ⟶ layout .finish [] (.blank :: marks out) := by
      change _ ⟶ leftView .finish [] (marks out)
      simpa only [List.append_nil] using scanLeft .finish rfl out [] []
    _ ⟶ (inputAt · out) := installBoundary (marks out)

private theorem oddDone (out : Nat) : work .eraseOdd 0 out ⟶ (inputAt · (out + 1)) := by
  rw [show (inputAt · (out + 1)) = layout .start [] (.boundary :: (marks out ++ [.mark])) by
    change layout .start [] (.boundary :: marks (out + 1)) = _
    rw [marks_snoc]]
  calc
    work .eraseOdd 0 out ⟶ leftView .finish (marks out) [.mark] := goLeft rfl
    _ ⟶ layout .finish [] (.blank :: (marks out ++ [.mark])) := by
      change _ ⟶ leftView .finish [] (marks out ++ [.mark])
      simpa only [List.append_nil] using scanLeft .finish rfl out [] [.mark]
    _ ⟶ layout .start [] (.boundary :: (marks out ++ [.mark])) := installBoundary _

private theorem evenPass (pairs out : Nat) :
    work .eraseEvenFirst (2 * pairs) out ⟶ (inputAt · (out + pairs)) := by
  induction pairs generalizing out with
  | zero => exact evenDone out
  | succ k ih =>
    rw [Nat.mul_succ, show out + (k + 1) = (out + 1) + k by omega]
    exact (evenOne (2 * k) out).trans (ih (out + 1))

private theorem oddPass (n out : Nat) :
    work .eraseOdd n out ⟶ (inputAt · (out + 3 * n + 1)) := by
  induction n generalizing out with
  | zero => exact oddDone out
  | succ k ih =>
    rw [show out + 3 * (k + 1) + 1 = (out + 3) + 3 * k + 1 by omega]
    exact (oddOne k out).trans (ih (out + 3))

private abbrev afterFirst (n : Nat) : Shape := layout .first [.boundary] (marks n)
private abbrev afterSecond (extra : List Symbol) : Shape :=
  layout .scanEven [.mark, .mark, .boundary] extra

private theorem startScan (k : Nat) : afterFirst (k + 2) ⟶ afterSecond (marks k) := by
  calc
    afterFirst (k + 2) ⟶ layout .second [.mark, .boundary] (.mark :: marks k) := goRight rfl
    _ ⟶ afterSecond (marks k) := goRight rfl

private theorem evenFromFirst (k : Nat) : afterFirst (2 * (k + 1)) ⟶ (inputAt · (k + 1)) := by
  rw [Nat.mul_succ]
  calc
    afterFirst (2 * k + 2) ⟶ afterSecond (marks (2 * k)) := startScan (2 * k)
    _ ⟶ layout .scanEven (marks (2 * k + 2) ++ [.boundary]) [] := by
      rw [marks_add, List.append_assoc]
      have h := scanPairs k [.mark, .mark, .boundary] []
      rw [List.append_nil] at h
      exact h
    _ ⟶ work .eraseEvenFirst (2 * k + 2) 0 := turnLeft rfl
    _ ⟶ (inputAt · (k + 1)) := by
      simpa only [Nat.mul_succ, Nat.zero_add] using evenPass (k + 1) 0

private theorem oddFromFirst (k : Nat) :
    afterFirst (2 * (k + 1) + 1) ⟶ (inputAt · (3 * (2 * (k + 1) + 1) + 1)) := by
  rw [Nat.mul_succ]
  calc
    afterFirst (2 * k + 2 + 1) ⟶ afterSecond (marks (2 * k) ++ [.mark]) := by
      rw [← marks_snoc, show 2 * k + 2 + 1 = (2 * k + 1) + 2 by omega]
      exact startScan (2 * k + 1)
    _ ⟶ layout .scanEven (marks (2 * k + 2) ++ [.boundary]) [.mark] := by
      rw [marks_add, List.append_assoc]
      exact scanPairs k [.mark, .mark, .boundary] [.mark]
    _ ⟶ layout .scanOdd (marks (2 * k + 2 + 1) ++ [.boundary]) [] := goRight rfl
    _ ⟶ work .eraseOdd (2 * k + 2 + 1) 0 := turnLeft rfl
    _ ⟶ (inputAt · (3 * (2 * k + 2 + 1) + 1)) := by
      simpa only [Nat.zero_add] using oddPass (2 * k + 2 + 1) 0

private theorem fromFirst (n : Nat) (hn : 1 < n) :
    afterFirst n ⟶ (inputAt · (collatzStep n)) := by
  let k := (n - 2) / 2
  by_cases h : n % 2 = 0
  · have he : n = 2 * (k + 1) := by dsimp [k]; omega
    have hd : n / 2 = k + 1 := by omega
    rw [collatzStep, ite_eq_left h, hd, he]
    exact evenFromFirst k
  · have ho : n = 2 * (k + 1) + 1 := by dsimp [k]; omega
    rw [collatzStep, ite_eq_right h, ho]
    exact oddFromFirst k

public theorem run_to_next (n : Nat) (hn : 1 < n) (x : Int) :
    ∃ steps > 0, ∃ y, machine.runFrom steps (inputAt x n) = some (inputAt y (collatzStep n)) := by
  obtain ⟨steps, y, h⟩ := fromFirst n hn (x + 1)
  refine ⟨steps + 1, Nat.zero_lt_succ _, y, ?_⟩
  have hstep : machine.step (inputAt x n) = some (afterFirst n (x + 1)) := rfl
  rw [machine.runFrom_succ, hstep]
  exact h

private theorem step_pos {n : Nat} (h : 0 < n) : 0 < collatzStep n := by
  unfold collatzStep
  split <;> omega

private theorem failsAfter {start next : Config State Symbol} {fuel steps : Nat}
    (hr : machine.runFrom steps start = some next) (hf : machine.runFrom fuel start = none) :
    steps < fuel ∧ machine.runFrom (fuel - steps) next = none := by
  have hlt : steps < fuel := by
    apply Nat.lt_of_not_ge
    intro hle
    rw [machine.runFrom_none_of_le hle hf] at hr
    contradiction
  refine ⟨hlt, ?_⟩
  have hsum : steps + (fuel - steps) = fuel := by omega
  rw [← hsum, machine.runFrom_add, hr] at hf
  exact hf

private theorem reachesOneOfFailure (fuel n : Nat) (x : Int) (hn : 0 < n)
    (h : machine.runFrom fuel (inputAt x n) = none) : ∃ k, (collatzStep^[k]) n = 1 := by
  induction fuel using Nat.strong_induction_on generalizing n x with
  | ind fuel ih =>
    by_cases hone : n = 1
    · exact ⟨0, hone⟩
    · obtain ⟨steps, hsteps, y, hr⟩ := run_to_next n (by omega) x
      obtain ⟨hlt, hf⟩ := failsAfter hr h
      obtain ⟨k, hk⟩ := ih (fuel - steps) (by omega) (collatzStep n) y (step_pos hn) hf
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩

private theorem failureOfReachesOne (k n : Nat) (x : Int) (hn : 0 < n)
    (h : (collatzStep^[k]) n = 1) : ∃ fuel, machine.runFrom fuel (inputAt x n) = none := by
  induction k generalizing n x with
  | zero =>
    have hone : n = 1 := h
    subst n
    exact ⟨3, rfl⟩
  | succ k ih =>
    by_cases hone : n = 1
    · subst n
      exact ⟨3, rfl⟩
    · obtain ⟨steps, _, y, hr⟩ := run_to_next n (by omega) x
      obtain ⟨fuel, hf⟩ := ih (collatzStep n) y (step_pos hn) (by
        rwa [Function.iterate_succ_apply] at h)
      exact ⟨steps + fuel, by rw [machine.runFrom_add, hr]; exact hf⟩

public theorem first_halt_iff (n : Nat) (hn : 0 < n) (x : Int) :
    (∃ steps, machine.FirstHaltFrom (inputAt x n) steps) ↔ ∃ k, (collatzStep^[k]) n = 1 := by
  constructor
  · rintro ⟨steps, hs⟩
    exact reachesOneOfFailure steps n x hn ((machine.firstHaltFrom_iff_first_none _ _).1 hs).1
  · rintro ⟨k, hk⟩
    have hf := failureOfReachesOne k n x hn hk
    refine ⟨Nat.find hf, (machine.firstHaltFrom_iff_first_none _ _).2 ⟨Nat.find_spec hf, ?_⟩⟩
    intro j hj
    exact Nat.find_min hf hj

end Silmaril.Computability.CollatzTM.Proofs
