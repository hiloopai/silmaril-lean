module

public import Silmaril.Computability.CappedSpace.BinaryCountdown.Defs

public section

namespace Silmaril.Proofs.Computability.CappedSpace.BinaryCountdown

open Silmaril.Computability
open Silmaril.Computability.CappedSpace
open Silmaril.Computability.CappedSpace.BinaryCountdown
open Silmaril.Semantics.Operational (StepsN)

theorem encode_length (width n : Nat) : (encode width n).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih => simp [encode, ih]

theorem value_encode {width n : Nat} (fits : n < 2 ^ width) : value (encode width n) = n := by
  induction width generalizing n with
  | zero => simp [encode, value]; omega
  | succ width ih =>
    rw [Nat.pow_succ] at fits
    have smaller : n / 2 < 2 ^ width := by omega
    simp only [encode, value, ih smaller]
    by_cases parity : n % 2 = 1 <;> simp [parity, Bool.toNat] <;> omega

theorem subtractOne_spec (bits : List Bool) :
    ((subtractOne bits).1 = true ↔ 0 < value bits) ∧
      value (subtractOne bits).2 = value bits - 1 ∧ (subtractOne bits).2.length = bits.length := by
  induction bits with
  | nil => simp [subtractOne, value]
  | cons first rest ih =>
    cases first with
    | true => simp [subtractOne, value, Bool.toNat]
    | false =>
      obtain ⟨positive, numeric, width⟩ := ih
      simp only [subtractOne, value, Bool.toNat, List.length_cons, width]
      cases result : (subtractOne rest).1 <;> simp [result] at positive ⊢ <;> omega

private theorem step_right {state target : State} {read write : Symbol} {left right : List Symbol}
    (action : machine.transition state read = some ⟨write, .right, target⟩) :
    machine.step (cursor state left (read :: right)) = some (cursor target (write :: left) right) := by
  simp [BusyBeaver.Machine.step, cursor, Turing.Tape.mk₂, action, Turing.ListBlank.tail_mk,
    Turing.ListBlank.cons_mk]

private theorem step_left {state target : State} {previous read write : Symbol} {left right : List Symbol}
    (action : machine.transition state read = some ⟨write, .left, target⟩) :
    machine.step (cursor state (previous :: left) (read :: right)) =
      some (cursor target left (previous :: write :: right)) := by
  simp [BusyBeaver.Machine.step, cursor, Turing.Tape.mk₂, action, Turing.ListBlank.tail_mk,
    Turing.ListBlank.cons_mk, Turing.ListBlank.head_mk]

/-- Borrowed low digits, nearest to the head first, followed by the lower marker. -/
private def borrowed (past : Nat) : List Symbol := List.replicate past (.bit true) ++ [.lower]

/-- Start at the last borrowed digit, or at the lower marker when none were borrowed. -/
private def before (state : State) (past : Nat) (suffix : List Symbol) : BusyBeaver.Config State Symbol :=
  match past with
  | 0 => cursor state [] (.lower :: suffix)
  | n + 1 => cursor state (borrowed n) (.bit true :: suffix)

private theorem cursor_inside {width : Nat} {state : State} {left right : List Symbol}
    (fits : left.length ≤ width + 1) : (workWindow width).Contains (cursor state left right).head := by
  change -(0 : Int) ≤ (left.length : Int) ∧ (left.length : Int) ≤ (width + 1 : Nat)
  omega

private theorem before_inside {width past : Nat} (fits : past ≤ width) (state : State) (suffix : List Symbol) :
    (workWindow width).Contains (before state past suffix).head := by
  cases past with
  | zero => exact cursor_inside (left := []) (Nat.zero_le _)
  | succ past =>
    apply cursor_inside
    simp [borrowed]
    omega

private theorem rewind_path (width past : Nat) (ok : Bool) (suffix : List Symbol) (fits : past ≤ width) :
    StepsN (TapeWindow.WindowStep (workWindow width) machine) (past + 1) (before (.rewind ok) past suffix)
      (cursor (.done ok) [.lower] (List.replicate past (.bit ok) ++ suffix)) := by
  induction past generalizing suffix with
  | zero =>
    exact .cons ⟨step_right rfl, cursor_inside (by simp)⟩ (.nil _)
  | succ past ih =>
    have taken : machine.step (before (.rewind ok) (past + 1) suffix) =
        some (before (.rewind ok) past (.bit ok :: suffix)) := by
      cases past <;> exact step_left rfl
    have inside := before_inside (Nat.le_of_succ_le fits) (.rewind ok) (.bit ok :: suffix)
    have tail := ih (.bit ok :: suffix) (Nat.le_of_succ_le fits)
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    exact .cons ⟨taken, inside⟩ tail

private theorem borrow_left {past : Nat} {ok : Bool} {read write : Symbol} {suffix : List Symbol}
    (action : machine.transition .borrow read = some ⟨write, .left, .rewind ok⟩) :
    machine.step (cursor .borrow (borrowed past) (read :: suffix)) =
      some (before (.rewind ok) past (write :: suffix)) := by
  cases past <;> exact step_left action

private theorem borrow_path (width : Nat) (remaining : List Bool) (past : Nat)
    (fits : past + remaining.length = width) :
    ∃ n, StepsN (TapeWindow.WindowStep (workWindow width) machine) n
      (cursor .borrow (borrowed past) (remaining.map Symbol.bit ++ [.upper]))
      (output (subtractOne remaining).1 (List.replicate past (subtractOne remaining).1 ++ (subtractOne remaining).2)) := by
  induction remaining generalizing past with
  | nil =>
    have room : past ≤ width := by simp at fits; omega
    refine ⟨past + 2, .cons ⟨borrow_left rfl, before_inside room (.rewind false) [.upper]⟩ ?_⟩
    simpa [output, subtractOne] using rewind_path width past false [.upper] room
  | cons first rest ih =>
    have widthEq : past + (rest.length + 1) = width := fits
    have room : past ≤ width := by omega
    cases first with
    | true =>
      let suffix := Symbol.bit false :: rest.map Symbol.bit ++ [.upper]
      refine ⟨past + 2, .cons ⟨borrow_left rfl, before_inside room (.rewind true) suffix⟩ ?_⟩
      simpa [output, subtractOne, suffix, List.append_assoc] using rewind_path width past true suffix room
    | false =>
      have roomNext : (borrowed (past + 1)).length ≤ width + 1 := by simp [borrowed]; omega
      have taken : machine.step (cursor .borrow (borrowed past) (.bit false :: rest.map Symbol.bit ++ [.upper])) =
          some (cursor .borrow (borrowed (past + 1)) (rest.map Symbol.bit ++ [.upper])) :=
        step_right rfl
      obtain ⟨n, path⟩ := ih (past + 1) (by omega)
      refine ⟨n + 1, .cons ⟨taken, cursor_inside roomNext⟩ ?_⟩
      simpa only [subtractOne, List.replicate_succ', List.append_assoc, List.singleton_append] using path

theorem run_subtractOne (bits : List Bool) :
    ∃ n, StepsN (TapeWindow.WindowStep (workWindow bits.length) machine) n (input bits)
      (output (subtractOne bits).1 (subtractOne bits).2) ∧
      machine.step (output (subtractOne bits).1 (subtractOne bits).2) = none := by
  obtain ⟨n, path⟩ := borrow_path bits.length bits 0 (Nat.zero_add _)
  exact ⟨n, path, rfl⟩

end Silmaril.Proofs.Computability.CappedSpace.BinaryCountdown
