module

public import Silmaril.Proofs.Computability.BusyBeaver.Nonhalting
import Mathlib.Tactic.FinCases

public section

namespace Silmaril.Computability.BusyBeaver.Proofs

private abbrev TwoStateMachine := Machine (Fin 2) (Fin 2)
private abbrev Entry := Option (Instruction (Fin 2) (Fin 2))

-- At depth at most five, the first six cells of a ray suffice. Every farther cell is blank.
private def rayCycle (m : TwoStateMachine) (before after : Nat) (side : Turing.Dir) : Bool :=
  match m.runFrom before Machine.initial, m.runFrom after Machine.initial with
  | some start, some last =>
    decide (start.state = last.state) &&
    decide (0 ≤ oriented side (last.head - start.head)) &&
    (List.range (after - before)).all (fun i =>
      match m.runFrom i start with
      | some c => decide (0 ≤ oriented side (c.head - start.head))
      | none => false) &&
    (List.range 6).all (fun i =>
      let position := oriented side (i : Int)
      decide (start.tape.nth position = last.tape.nth position))
  | _, _ => false

private theorem rayCycle_sound {m : TwoStateMachine} {before after : Nat} {side : Turing.Dir}
    (order : before < after) (bound : after ≤ 5) (checked : rayCycle m before after side = true)
    {n : Nat} : n ∉ m.haltTime := by
  unfold rayCycle at checked
  split at checked
  next start last hStart hLast =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨state, drift⟩, stays⟩, ray⟩ := checked
    have hSum : before + (after - before) = after := by omega
    have finish := hLast
    rw [← hSum, m.runFrom_add, hStart] at finish
    refine no_haltTime_of_ray_cycle hStart (by omega) finish ?_ drift state ?_
    · intro i hi c hc
      have test := List.all_eq_true.mp stays i (List.mem_range.mpr hi)
      simpa [hc] using test
    · intro position onSide
      let offset := (oriented side position).toNat
      have hOffset : (offset : Int) = oriented side position := Int.toNat_of_nonneg onSide
      by_cases close : offset < 6
      · have test := List.all_eq_true.mp ray offset (List.mem_range.mpr close)
        have hPosition : oriented side (offset : Int) = position := by
          rw [hOffset]
          cases side <;> simp [oriented]
        simpa [hPosition] using test
      · have hBefore : position < -(before : Int) ∨ (before : Int) < position := by
          cases side <;> simp only [oriented] at hOffset <;> omega
        have hAfter : position < -(after : Int) ∨ (after : Int) < position := by
          cases side <;> simp only [oriented] at hOffset <;> omega
        rw [runFrom_blank_outside hStart position hBefore, runFrom_blank_outside hLast position hAfter]
  next => contradiction

private def classifies (m : TwoStateMachine) : Bool :=
  ((List.finRange 2).all fun q => (List.finRange 2).all fun a => (m.transition q a).isSome) ||
  (m.haltWithin 6).isSome ||
  (List.range 6).any (fun after => (List.range after).any fun before =>
    rayCycle m before after .left || rayCycle m before after .right)

private theorem classifies_sound {m : TwoStateMachine} (checked : classifies m = true)
    {n : Nat} (hn : n ∈ m.haltTime) : n ≤ 6 := by
  simp only [classifies, Bool.or_eq_true] at checked
  rcases checked with (total | halts) | cycle
  · have hTotal q a := List.all_eq_true.mp (List.all_eq_true.mp total q (List.mem_finRange q))
        a (List.mem_finRange a)
    exact (no_haltTime_of_total hTotal hn).elim
  · cases hFuel : m.haltWithin 6 with
    | none => simp [hFuel] at halts
    | some count =>
      obtain ⟨hCount, hLe⟩ := (m.haltWithin_realizes 6 count).1 hFuel
      exact Part.mem_unique hn hCount ▸ hLe
  · obtain ⟨after, ha, test⟩ := List.any_eq_true.mp cycle
    obtain ⟨before, hb, test⟩ := List.any_eq_true.mp test
    have hOrder := List.mem_range.mp hb
    have hBound : after ≤ 5 := by have := List.mem_range.mp ha; omega
    simp only [Bool.or_eq_true] at test
    rcases test with left | right
    · exact (rayCycle_sound hOrder hBound left hn).elim
    · exact (rayCycle_sound hOrder hBound right hn).elim

/-- Code zero is undefined. The other eight codes list all write, move and target triples. -/
private def entry (code : Fin 9) : Entry :=
  match code.val with
  | 0 => none
  | 1 => some ⟨0, .left, 0⟩
  | 2 => some ⟨0, .left, 1⟩
  | 3 => some ⟨0, .right, 0⟩
  | 4 => some ⟨0, .right, 1⟩
  | 5 => some ⟨1, .left, 0⟩
  | 6 => some ⟨1, .left, 1⟩
  | 7 => some ⟨1, .right, 0⟩
  | _ => some ⟨1, .right, 1⟩

private theorem entry_surjective : Function.Surjective entry := by
  rintro (_ | ⟨write, move, target⟩)
  · exact ⟨0, rfl⟩
  · fin_cases write <;> cases move <;> fin_cases target <;>
      first | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
            | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩

private def table (a b c d : Entry) : TwoStateMachine :=
  ⟨fun q x => if q = 0 then (if x = 0 then a else b) else (if x = 0 then c else d)⟩

private theorem table_complete (m : TwoStateMachine) :
    table (m.transition 0 0) (m.transition 0 1) (m.transition 1 0) (m.transition 1 1) = m := by
  cases m with
  | mk transition =>
    unfold table
    congr 1
    funext q x
    fin_cases q <;> fin_cases x <;> rfl

private def checkTables (a : Fin 9) : Bool :=
  (List.finRange 9).all fun b => (List.finRange 9).all fun c => (List.finRange 9).all fun d =>
    classifies (table (entry a) (entry b) (entry c) (entry d))

-- Split the kernel check by the first entry so each block checks 729 tables.
private theorem checkTables_true (a : Fin 9) : checkTables a = true := by
  fin_cases a <;> decide +kernel

theorem twoState_upper (m : Machine (Fin 2) (Fin 2)) {n : Nat} (hn : n ∈ m.haltTime) :
    n ≤ 6 := by
  obtain ⟨a, ha⟩ := entry_surjective (m.transition 0 0)
  obtain ⟨b, hb⟩ := entry_surjective (m.transition 0 1)
  obtain ⟨c, hc⟩ := entry_surjective (m.transition 1 0)
  obtain ⟨d, hd⟩ := entry_surjective (m.transition 1 1)
  have checked := List.all_eq_true.mp (checkTables_true a) b (List.mem_finRange b)
  have checked := List.all_eq_true.mp checked c (List.mem_finRange c)
  have checked := List.all_eq_true.mp checked d (List.mem_finRange d)
  rw [ha, hb, hc, hd, table_complete] at checked
  exact classifies_sound checked hn

end Silmaril.Computability.BusyBeaver.Proofs
