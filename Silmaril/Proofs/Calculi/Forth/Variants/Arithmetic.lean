module

public import Silmaril.Calculi.Forth.Variants.Defs
public import Silmaril.Calculi.Forth.Thms

public section

namespace Silmaril.Calculi.Forth.Variants.Proofs

theorem lookupMap {A B : Type} (entries : List (Nat × A)) (f : A → B) (n : Nat) :
    lookup n (entries.map fun (k, a) => (k, f a)) = (lookup n entries).map f := by
  induction entries with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, a⟩
    by_cases h : n = k <;> simp [lookup, h, ih]

open Signed

theorem applyModular (w : Nat) (op : Concrete.Prim) (s : List Int) :
    Signed.apply op (s.map (BitVec.ofInt w)) =
      (op.apply (operands w op s)).map (List.map (BitVec.ofInt w)) := by
  cases op
  case stack op => exact StackOp.apply_map _ op s
  all_goals rcases s with _ | ⟨b, _ | ⟨a, s⟩⟩
  all_goals simp only [List.map_nil, List.map_cons, Signed.apply, operands, Concrete.Prim.apply,
    Except.map, BitVec.toInt_ofInt, wrap, Int.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul]
  split <;> simp

theorem stepSafe (w : Nat) (p : Concrete.Program) (c : State Int Nat Concrete.Prim)
    (h : safeAt w c) : (modular w p).step c = p.machine.step c := by
  rcases c with ⟨_ | ⟨word, ws⟩, s, ks⟩
  · cases ks <;> rfl
  cases word with
  | lit _ | call _ => rfl
  | prim op =>
    have e : operands w op s = s := eq_of_beq h
    simp only [Machine.step, modular, e, Concrete.Program.machine]
  | branch y n =>
    cases s with
    | nil => rfl
    | cons a s =>
      have e : (wrap w a != 0) = (a != 0) := eq_of_beq h
      simp only [Machine.step, modular, e, Concrete.Program.machine]
      rfl

theorem runSafe (w : Nat) (p : Concrete.Program) (n : Nat) (c : State Int Nat Concrete.Prim)
    (h : safe w p n c) : (modular w p).run n c = p.machine.run n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [safe, Bool.and_eq_true] at h
    rw [Machine.run, stepSafe w p c h.1, Machine.run]
    cases e : p.machine.step c with
    | halt _ => rfl
    | more d => exact ih d (by simpa only [e] using h.2)

end Silmaril.Calculi.Forth.Variants.Proofs
