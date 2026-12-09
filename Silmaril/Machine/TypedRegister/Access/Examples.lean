module

public import Silmaril.Machine.TypedRegister.Access.Thms
public import Silmaril.SSA.Sail.Defs

/-!
# Two toy instruction groups over a heterogeneous register file

Transfer copies RAX into RBX and returns unit. Arithmetic writes RAX and returns
the new word. The two groups have disjoint destinations, yet order matters.
Only the names and the word size are x86-inspired.
-/

@[expose] public section

namespace Silmaril.Machine.TypedRegister.Access.Examples

open MemInterface V2.StepCat
open Silmaril.Sail.BitVec (BinOp Width w64)

inductive Reg where
  | rax | rbx | flag
  deriving DecidableEq

def bank : Context Reg (Option Width) :=
  ⟨fun | .rax | .rbx => some w64 | .flag => none⟩

def Value : Option Width → Type
  | some w => BitVec w.val
  | none => Bool

def words (i : Reg) : Prop := i = .rax ∨ i = .rbx

def raxToWords : Map (bank.select (· = .rax)) (bank.select words) :=
  bank.widen (fun _ h => Or.inl h)

example : raxToWords.comp (bank.inclusion words) = bank.inclusion (· = .rax) := rfl

/-- Change both the name space and the type codes without converting any values. -/
def scratch : Context Unit Width := ⟨fun _ => w64⟩

def scratchToRbx : Map scratch bank := ⟨fun _ => .rbx, some, fun _ => rfl⟩

example (s : bank.State Value) : scratchToRbx.project s () = s .rbx := rfl

/-- A well-typed collapse of both word cells. Reads can still be projected. -/
def collapse : Map bank bank where
  idMap | .rax | .rbx => .rax | .flag => .flag
  codeMap := id
  typed i := by cases i <;> rfl

example : ¬ collapse.IsEmbedding := fun h => Reg.noConfusion (h (a₁ := .rax) (a₂ := .rbx) rfl)

inductive Instr where
  | copy
  | alu (op : BinOp)

def Instr.Reply : Instr → Type
  | .copy => Unit
  | .alu _ => BitVec 64

def instructions : Interface := ⟨Instr, Instr.Reply⟩

def transfer (c : Instr) : Prop := c = .copy

def arithmetic (c : Instr) : Prop := ∃ op, c = .alu op

def both (c : Instr) : Prop := transfer c ∨ arithmetic c

def fromTransfer : Interface.Hom (instructions.select transfer) (instructions.select both) :=
  instructions.widen (fun _ h => Or.inl h)

def fromArithmetic : Interface.Hom (instructions.select arithmetic) (instructions.select both) :=
  instructions.widen (fun _ h => Or.inr h)

example (op : BinOp) : ¬ transfer (.alu op) := by simp [transfer]

example (op : BinOp) (x : BitVec 64) :
    fromArithmetic.replyMap ⟨.alu op, ⟨op, rfl⟩⟩ x = x := rfl

def dest : Instr → Reg
  | .copy => .rbx
  | .alu _ => .rax

/-- The type checks the register footprint of each branch. -/
def body : (c : Instr) → Program bank Value words (· = dest c) c.Reply
  | .copy =>
    .request ⟨⟨.rax, .read⟩, Or.inl rfl⟩ fun a =>
    .request ⟨⟨.rbx, .write a⟩, rfl⟩ .ret
  | .alu op =>
    .request ⟨⟨.rax, .read⟩, Or.inl rfl⟩ fun a =>
    .request ⟨⟨.rbx, .read⟩, Or.inr rfl⟩ fun b =>
    let result := op.denote (w := 64) a b
    .request ⟨⟨.rax, .write result⟩, rfl⟩ fun _ => .ret result

def machine : StepModel instructions :=
  ⟨bank.State Value, fun s c => execute bank Value (body c) s⟩

example (p : V2.Free.FreeI (instructions.select arithmetic) (BitVec 64))
    (s : bank.State Value) :
    Supported.run (restrict (instructions.inclusion arithmetic) machine) p s =
      Supported.run machine (Supported.translate (instructions.inclusion arithmetic) p) s :=
  Supported.run_restrict _ machine p s

theorem step_frame (c : Instr) (s : bank.State Value) (i : Reg) (h : i ≠ dest c) :
    (machine.step s c).2 i = s i :=
  execute_frame bank Value (body c) s i h

def initial : bank.State Value
  | .rax => 1#64
  | .rbx => 0#64
  | .flag => false

/-- Copy changes a subsequent add's input even though the two writes are disjoint. -/
theorem order_matters :
    (machine.step (machine.step initial .copy).2 (.alu .addi)).2 .rax ≠
    (machine.step (machine.step initial (.alu .addi)).2 .copy).2 .rax := by
  change (2#64) ≠ (1#64)
  decide

/-- info: 'Silmaril.Machine.MemInterface.Supported.run_translate' does not depend on any axioms -/
#guard_msgs in
#print axioms Supported.run_translate

/-- info: 'Silmaril.Machine.TypedRegister.Access.run_inclusion' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_inclusion

/-- info: 'Silmaril.Machine.TypedRegister.Access.execute_frame' does not depend on any axioms -/
#guard_msgs in
#print axioms execute_frame

/-- info: 'Silmaril.Machine.TypedRegister.Access.execute_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms execute_agree

end Silmaril.Machine.TypedRegister.Access.Examples
