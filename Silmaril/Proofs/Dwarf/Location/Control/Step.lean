module

public import Silmaril.Dwarf.Location.Control.Defs
import Silmaril.Proofs.Dwarf.Location.Control.Code

public section

namespace Silmaril.Proofs.Dwarf.Location.Control

open Silmaril.Dwarf.Location Silmaril.Dwarf.Location.Control

theorem bind_ok {α β : Type} {r : Except Error α} {f : α → Except Error β} {v : β} :
    (r >>= f) = .ok v ↔ ∃ x, r = .ok x ∧ f x = .ok v := by
  cases r <;> simp [bind, Except.bind]

theorem fault_ok {α : Type} (r : Except Fault α) (x : α) :
    r.mapError Error.fault = .ok x ↔ r = .ok x := by
  cases r <;> simp [Except.mapError]

private theorem unary_iff (op : Unary) (m : Machine) (x z : Nat) :
    op.apply m x = .ok z ↔ op.Rel m x z := by
  cases op <;> simp [Unary.Rel, Unary.apply, fault_ok] <;> grind

theorem arithmetic_iff (op : Arithmetic) (s : Size) (x y z : Nat) :
    op.apply s x y = .ok z ↔ op.Rel s x y z := by
  cases op <;> simp [Arithmetic.Rel, Arithmetic.apply, fault_ok, Int.shiftRight_eq_div_pow] <;> grind

private theorem jump_iff (next : Nat) (d : Int) (stack : List Nat) (t : State)
    (h : 0 ≤ (next : Int) + d) :
    State.mk ((next : Int) + d).toNat stack false = t ↔ Jump next d stack t := by
  cases t
  simp only [State.mk.injEq, Jump]
  grind

private theorem advance_iff (m : Machine) (fb : Option Nat) (i : Instruction)
    (stack : List Nat) (t : State)
    (legal : ∀ d, i.op.displacement = some d → 0 ≤ (i.next : Int) + d) :
    advance m fb i stack = .ok t ↔ Effect m fb i.next t i.op stack := by
  obtain ⟨pos, next, op⟩ := i
  cases op
  case push =>
    simp [advance, Effect, bind_ok, fault_ok, pure, Except.pure, eq_comm (a := t)]
  case unary =>
    cases stack <;> simp [advance, Effect, bind_ok, unary_iff, pure, Except.pure, eq_comm (a := t)]
  case binary =>
    match stack with
    | [] | [_] => simp [advance, Effect]
    | _ :: _ :: _ =>
      simp [advance, Effect, bind_ok, arithmetic_iff, pure, Except.pure, eq_comm (a := t)]
  case pick n =>
    cases h : stack[n]? <;> simp [advance, Effect, h, pure, Except.pure, eq_comm]
  case skip d => simpa [advance, Effect, pure, Except.pure] using jump_iff next d stack t (legal d rfl)
  case bra d =>
    cases stack with
    | nil => simp [advance, Effect]
    | cons x xs =>
      by_cases zero : x = 0
      · simp [advance, Effect, zero, pure, Except.pure, eq_comm]
      · simpa [advance, Effect, zero, pure, Except.pure] using jump_iff next d xs t (legal d rfl)
  all_goals
    match stack with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ =>
      simp [advance, Effect, pure, Except.pure, eq_comm]

theorem step_iff (p : Checked) (m : Machine) (fb : Option Nat) (s t : State) :
    step p m fb s = .ok t ↔ Step p.val m fb s t := by
  have eff (i : Instruction) (hi : i ∈ p.val.code) :=
    advance_iff m fb i s.stack t (fun d hd => (target_spec p i d hi hd).1)
  constructor
  · unfold step
    cases h : p.val.fetch s.ip with
    | none => simp
    | some i =>
      obtain ⟨hi, pos⟩ := (fetch_iff ..).mp h
      exact fun ht => ⟨i, hi, pos, (eff i hi).mp ht⟩
  · rintro ⟨i, hi, pos, ht⟩
    rw [step, (fetch_iff p s.ip i).mpr ⟨hi, pos⟩]
    exact (eff i hi).mpr ht

end Silmaril.Proofs.Dwarf.Location.Control
