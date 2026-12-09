module

public import Silmaril.Semantics.MaurerExamples.Bit.Thms
public import Silmaril.Semantics.MaurerExamples.Bank.Thms
public import Silmaril.Semantics.MaurerMachine.Category.Thms

/-! Embed a single bit in the bank's flag over any fixed initial registers. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerExamples

open MaurerMachine CategoryTheory

/-- A nonempty instruction path from a bit state back to itself. -/
def flipLoop (s : Bit.machine.StateObj) : s ⟶ s :=
  ⟨[.flip, .flip], Bit.run_flip_flip s⟩

def embed (r : Bank.Registers) (s : Bit.State) : Bank.State := Bank.state (s.val ()) r

def project (s : Bank.State) : Bit.State := Bit.state (Bank.flag s)

@[simp] theorem project_embed (r : Bank.Registers) (s : Bit.State) :
    project (embed r s) = s := by simp [project, embed]

@[simp] theorem embed_project (s : Bank.State) :
    embed (Bank.regs s) (project s) = s := Bank.state_flag_regs s

/-- Lift the function itself. No representative instruction has to be chosen. -/
def liftOp (o : Bit.computer.Op) : Bank.computer.Op :=
  ⟨fun s => embed (Bank.regs s) (o.val (project s)), by
    rcases o with ⟨_, a, rfl⟩
    exact ⟨.onFlag a, rfl⟩⟩

/-- An operation on the flag leaves all register data unchanged. -/
def includeBit (r : Bank.Registers) : Computer.Hom Bit.computer Bank.computer where
  state := embed r
  op := liftOp
  map_step o s := by
    change embed r (o.val s) = embed r (o.val (project (embed r s)))
    rw [project_embed]

/-- The same embedding on named instructions preserves post-step replies. -/
def includeFlag (r : Bank.Registers) : Machine.Hom Bit.machine Bank.machine where
  toHom := includeBit r
  action := Bank.Action.onFlag
  map_op _ := rfl
  map_reply a s := by
    change Bit.machine.reply a s = Bank.machine.reply (.onFlag a) (embed r s)
    simp [embed]

end Silmaril.Semantics.MaurerExamples
