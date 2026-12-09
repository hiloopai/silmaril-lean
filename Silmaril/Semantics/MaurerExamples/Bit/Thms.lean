module

public import Silmaril.Semantics.MaurerExamples.Bit.Defs
public import Silmaril.Semantics.MaurerMachine.Thms

/-! Flipping twice restores memory and produces two opposite replies. -/

public section

namespace Silmaril.Semantics.MaurerExamples.Bit

open MaurerMachine

@[simp] theorem state_val (s : State) : state (s.val ()) = s := rfl

@[simp] theorem step (a : Action) (s : State) :
    machine.step a s = state (applyBit a (s.val ())) := rfl

@[simp] theorem reply (a : Action) (s : State) :
    machine.reply a s = applyBit a (s.val ()) :=
  (machine.reply_eq_iff a s _).2 rfl

theorem run_flip_flip (s : State) :
    computer.run [operation .flip, operation .flip] s = s := by
  change state (!!s.val ()) = s
  rw [Bool.not_not, state_val]

theorem replies_flip_flip (s : State) :
    machine.replies [.flip, .flip] s = [!(s.val ()), s.val ()] := by
  simp [Machine.replies, applyBit, state]

end Silmaril.Semantics.MaurerExamples.Bit
