module

public import Silmaril.Computability.BusyBeaver.ZFC549.Outer.Defs
import Silmaril.Proofs.Computability.BusyBeaver.WadeOuter

public section

namespace Silmaril.Computability.BusyBeaver.ZFC549.Outer

open Checker

/-- Each packed continuation is exhausted in a finite scheduling history. -/
theorem reaches_reload (remaining nextproof : Nat) :
    Cursor.Reaches ⟨remaining, nextproof⟩ ⟨0, nextproof⟩ :=
  Proofs.reaches_reload remaining nextproof

/-- Starting with zero cursors, the scheduler visits every candidate boundary in order,
with the return test ignored. -/
theorem reaches_candidate (n : Nat) : Cursor.Reaches ⟨0, 0⟩ ⟨0, n⟩ :=
  Proofs.reaches_candidate n

/-- A live loop can follow a scheduling history unless its body returns along the way. -/
theorem live_or_return (body : Command → Stack → Option Stack) {start finish : Cursor}
    (h : Cursor.Reaches start finish) (initial : Stack) :
    (∃ stack, LiveReaches body (start, initial) (finish, stack)) ∨
      ∃ c stack, LiveReaches body (start, initial) (c, stack) ∧
        Cursor.Reaches c finish ∧ body c.command stack = none :=
  Proofs.live_or_return body h initial

/-- The prior opcode-17 witness as an exact candidate number. -/
theorem witnessPayload_eq : witnessPayload = 35201709282492 :=
  Proofs.witnessPayload_eq

/-- The five commands immediately preceding the scheduled witness. -/
theorem beforeWitness_commands :
    let c : Cursor := ⟨1, witnessPayload - 3⟩
    let d := c.advance
    let e := d.advance
    let f := e.advance
    let g := f.advance
    [c.command, d.command, e.command, f.command, g.command] =
        [⟨0, 0, 0, 0⟩, ⟨14, 4, 87, 1⟩, ⟨15, 3, 88, 0⟩, ⟨0, 0, 0, 0⟩, ⟨16, 2, 89, 0⟩] ∧
      g.advance = ⟨0, witnessPayload⟩ :=
  Proofs.beforeWitness_commands

/-- The five-command suffix lies on the history from zero with the return test erased. -/
theorem reaches_suffix_start : Cursor.Reaches ⟨0, 0⟩ ⟨1, witnessPayload - 3⟩ :=
  Proofs.reaches_suffix_start

/-- The witness is the first attempted command after its candidate reload. -/
theorem witness_command : Cursor.command ⟨0, witnessPayload⟩ = ⟨17, 1, 0, 12⟩ :=
  Proofs.witness_command

/-- Any body that returns on the witness command from every incoming stack must
return by this candidate in the lifted source model. -/
theorem return_by_witness (body : Command → Stack → Option Stack) (initial : Stack)
    (hWitness : ∀ stack, body ⟨17, 1, 0, 12⟩ stack = none) :
    ∃ c stack, LiveReaches body (⟨0, 0⟩, initial) (c, stack) ∧
      Cursor.Reaches c ⟨0, witnessPayload⟩ ∧ body c.command stack = none :=
  Proofs.return_by_witness body initial hWitness

/-- The predecessor's DET cannot match GEN's universal formula. It restores
the earlier B1 below a zero top. -/
theorem predecessor_step (incoming : Stack) (slot14 : Nat) :
    step ⟨16, 2, 89, 0⟩ (predecessorStack incoming slot14) =
      some ⟨0, pair b1Zero (pair incoming.top incoming.tail)⟩ :=
  Proofs.predecessor_step incoming slot14

/-- Under the stated source suffix effects, the incoming stack at the witness
reload cannot be the empty stack used by the original local example. -/
theorem predecessor_step_ne_empty (incoming : Stack) (slot14 : Nat) :
    step ⟨16, 2, 89, 0⟩ (predecessorStack incoming slot14) ≠ some ⟨0, 0⟩ :=
  Proofs.predecessor_step_ne_empty incoming slot14

/-- The five source stack effects yield a live suffix ending at the witness reload
with a nonempty stack, regardless of the earlier history or the result of slot 14. -/
theorem live_suffix (body : Command → Stack → Option Stack) (incoming : Stack) (slot14 : Nat)
    (hB1 : ∀ s, body ⟨0, 0, 0, 0⟩ s = some (s.push b1Zero))
    (h14 : ∀ s, body ⟨14, 4, 87, 1⟩ s = some (s.push slot14))
    (hGen : ∀ s, body ⟨15, 3, 88, 0⟩ s = some ⟨pair 4 (pair s.top 3), s.tail⟩)
    (hDet : ∀ s, body ⟨16, 2, 89, 0⟩ s = step ⟨16, 2, 89, 0⟩ s) :
    ∃ stack, LiveReaches body (⟨1, witnessPayload - 3⟩, incoming)
      (⟨0, witnessPayload⟩, stack) ∧ stack ≠ ⟨0, 0⟩ :=
  Proofs.live_suffix body incoming slot14 hB1 h14 hGen hDet

/-- Source-level acceptance is independent of the incoming stack. -/
theorem witness_hits_every_stack (stack : Stack) :
    checkCandidate witnessPayload stack = .hit ⟨1, pair stack.top stack.tail⟩ :=
  Proofs.witness_hits_every_stack stack

/-- With the pinned emitter's additive behavior, this local matcher cannot
leave the exit value in the top register. -/
theorem additiveResult_ne_exit (minor major conclusion : Nat) :
    additiveResult minor major conclusion ≠ 1 :=
  Proofs.additiveResult_ne_exit minor major conclusion

end Silmaril.Computability.BusyBeaver.ZFC549.Outer
