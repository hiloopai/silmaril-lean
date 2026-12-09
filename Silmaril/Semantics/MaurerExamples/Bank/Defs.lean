module

public import Silmaril.Semantics.MaurerExamples.Bit.Defs
public import Silmaril.Semantics.MaurerExamples.Storage.Thms
public import Silmaril.Semantics.MaurerMachine.Thms

/-! A register bank with natural-number arithmetic and a persistent Boolean flag. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerExamples.Bank

open MaurerMachine

inductive Action where
  | onFlag (a : Bit.Action)
  | load (dst n : Nat)
  | add (src dst : Nat)
  | test (i : Nat)
  deriving DecidableEq, Repr

/-- Only `test` and `onFlag` can change the reply cell. Addition reads both
operands before writing, so an aliased add doubles the register. -/
def exec (a : Action) (s : State) : State :=
  let r := regs s
  match a with
  | .onFlag f => state (Bit.applyBit f (flag s)) r
  | .load i n => state (flag s) (write r i n)
  | .add x y => state (flag s) (write r y (r.val y + r.val x))
  | .test i => state (r.val i != 0) r

abbrev computer : Computer where
  M := Option Nat
  B := Nat
  S := memories
  O := Set.range exec
  base_nontrivial := inferInstance
  splice := splice
  finiteDiff := finiteDiff

def operation (a : Action) : computer.Op := ⟨exec a, ⟨a, rfl⟩⟩

/-- Every instruction replies with the current flag after execution. -/
abbrev machine : Machine where
  computer := computer
  memory_nonempty := ⟨none⟩
  A := Action
  interp a := (operation a, none)
  encode := Bool.toNat
  encode_injective := by intro b c; cases b <;> cases c <;> simp
  reply_valid := fun _ s => s.property.1

/-- Add register `x` into `y` exactly `k` times, then report whether `y` is nonzero. -/
def accumulate (x y k : Nat) : List Action :=
  List.replicate k (.add x y) ++ [.test y]

@[simp] theorem step_onFlag (a : Bit.Action) (s : State) :
    machine.step (.onFlag a) s = state (Bit.applyBit a (flag s)) (regs s) := rfl

@[simp] theorem step_load (i n : Nat) (s : State) :
    machine.step (.load i n) s = state (flag s) (write (regs s) i n) := rfl

@[simp] theorem step_add (x y : Nat) (s : State) :
    machine.step (.add x y) s =
      state (flag s) (write (regs s) y ((regs s).val y + (regs s).val x)) := rfl

@[simp] theorem step_test (i : Nat) (s : State) :
    machine.step (.test i) s = state ((regs s).val i != 0) (regs s) := rfl

/-- Extract the post-step flag even though the machine's base also contains data values. -/
@[simp] theorem reply (a : Action) (s : State) :
    machine.reply a s = flag (machine.step a s) :=
  (machine.reply_eq_iff a s _).2 (flag_value _)

end Silmaril.Semantics.MaurerExamples.Bank
