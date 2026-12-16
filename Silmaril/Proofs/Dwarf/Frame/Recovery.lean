module

public import Silmaril.Dwarf.Frame.Recovery.Defs

public section

namespace Silmaril.Proofs.Dwarf.Frame

open Silmaril.Dwarf.Frame

private theorem bind_ok {α β : Type} (x : Except Error α) (f : α → Except Error β) (b : β) :
    x.bind f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Except.bind]

private theorem word_ok (w : Width) (a v : Nat) :
    w.word a = .ok v ↔ a = v ∧ v < w.limit := by
  unfold Width.word
  split <;> grind

private theorem add_ok (w : Width) (b : Nat) (d : Int) (v : Nat) :
    w.add b d = .ok v ↔ w.Displaced b d v := by
  simp only [Width.add, Width.Displaced]
  split <;> simp [word_ok] <;> omega

private theorem register_ok (m : Machine) (r v : Nat) :
    m.readReg r = .ok v ↔ m.RegisterHolds r v := by
  unfold Machine.readReg Machine.RegisterHolds
  cases m.reg r <;> simp [word_ok]

private theorem load_ok (m : Machine) (a v : Nat) :
    m.readWord a = .ok v ↔ m.WordHolds a v := by
  unfold Machine.readWord Machine.WordHolds
  by_cases h : a + m.width.bytes ≤ m.width.limit
  · cases m.load a <;> simp [h, word_ok]
  · simp [h]

theorem cfa_ok (rule : CfaRule) (m : Machine) (eval : Evaluator) (v : Nat) :
    rule.recover m eval = .ok v ↔ rule.Holds m eval v := by
  cases rule <;> simp [CfaRule.recover, CfaRule.Holds, bind_ok, register_ok, add_ok, word_ok]
  grind

theorem column_ok (rule : Rule) (m : Machine) (cfa r : Nat) (eval : Evaluator) (v : Nat) :
    rule.recover m cfa r eval = .ok v ↔ rule.Holds m cfa r eval v := by
  cases rule <;>
    simp [Rule.recover, Rule.Holds, bind_ok, register_ok, add_ok, word_ok, load_ok]
  grind

private theorem compare_ok (x : Except Error Nat) (expected : Nat) (f : Nat → Except Error Unit)
    (mismatch : Nat → Error) :
    (x.bind fun actual => if actual = expected then f actual else .error (mismatch actual))
      = .ok () ↔ x = .ok expected ∧ f expected = .ok () := by
  cases x with
  | error _ => simp [Except.bind]
  | ok actual =>
    by_cases h : actual = expected <;> simp [Except.bind, h]

private theorem columns_ok (rules : Rules) (m : Machine) (cfa : Nat) (eval : Evaluator)
    (columns : List (Nat × Nat)) :
    checkColumns rules m cfa eval columns = .ok () ↔
      ∀ p ∈ columns, (rules.reg p.1).Holds m cfa p.1 eval p.2 := by
  induction columns with
  | nil => simp [checkColumns]
  | cons p rest ih =>
    obtain ⟨r, v⟩ := p
    simp only [checkColumns, compare_ok, column_ok, ih, List.forall_mem_cons]

theorem validate_ok (rules : Rules) (returnReg : Nat) (m : Machine) (s : Snapshot)
    (eval : Evaluator) :
    validate rules returnReg m s eval = .ok () ↔ Agrees rules returnReg m s eval := by
  simp only [validate, compare_ok, cfa_ok, columns_ok, Agrees]

end Silmaril.Proofs.Dwarf.Frame
