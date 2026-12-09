module

public import Silmaril.Semantics.MaurerExamples.Storage.Defs
import Silmaril.Proofs.Semantics.MaurerExamples.Storage

/-! State laws and the correspondence between memories and flag/register pairs. -/

public section

namespace Silmaril.Semantics.MaurerExamples.Bank

theorem splice (s t : State) (v : Option Nat → Nat)
    (hv : ∀ m, v m = s.val m ∨ v m = t.val m) : v ∈ memories :=
  Proofs.Semantics.MaurerExamples.splice s t v hv

theorem finiteDiff (s t : State) : {m | s.val m ≠ t.val m}.Finite :=
  Proofs.Semantics.MaurerExamples.finiteDiff s t

theorem flag_value (s : State) : s.val none = (flag s).toNat := by
  obtain ⟨b, h⟩ := s.property.1
  cases b <;> simp [flag, h]

@[simp] theorem flag_state (b : Bool) (r : Registers) : flag (state b r) = b := by
  cases b <;> rfl

@[simp] theorem regs_state (b : Bool) (r : Registers) : regs (state b r) = r := rfl

@[simp] theorem state_flag_regs (s : State) : state (flag s) (regs s) = s := by
  apply Subtype.ext
  funext m
  cases m <;> first | exact (flag_value s).symm | rfl

@[simp] theorem write_eq (r : Registers) (i n : Nat) : (write r i n).val i = n :=
  Function.update_self _ _ _

@[simp] theorem write_ne (r : Registers) (i n j : Nat) (h : j ≠ i) :
    (write r i n).val j = r.val j :=
  Function.update_of_ne h _ _

@[simp] theorem write_self (r : Registers) (i : Nat) : write r i (r.val i) = r :=
  Subtype.ext (Function.update_eq_self _ _)

@[simp] theorem write_write (r : Registers) (i m n : Nat) :
    write (write r i m) i n = write r i n := by
  apply Subtype.ext
  funext j
  by_cases h : j = i <;> simp [h]

end Silmaril.Semantics.MaurerExamples.Bank
