module

public import Silmaril.Machine.Ghidra.Backends.Codec.Defs
import Silmaril.Proofs.Machine.Ghidra.Backends.Codec.Correctness

/-! Contracts for the shared codec graph. Python emission and execution
through the external toolchains have separate checks. -/

public section

namespace Silmaril.Machine.Ghidra.Backends.Codec

open Varint.Codec

/-- Admission checks every raw packet. No edit can pass as the pinned profile. -/
theorem lower_iff (p : List Instr) (g : Graph) :
    lower p = .ok g ↔ p = code ∧ g = codecCFG :=
  Proofs.lower_iff p g

/-- Erasing the raw diagnostic trace recovers the existing invocation API. -/
theorem source_result (p : List Instr) (entry : Entry) (l : Layout)
    (x : UInt64) (s : State) (fuel : Nat) :
    observe entry (source p entry l x s fuel) = invoke p entry l x s fuel :=
  Proofs.source_result p entry l x s fuel

/-- The entire trace agrees, including every register, memory cell and event
prefix after each completed IMARK, as do first faults and return states. -/
theorem trace_eq (entry : Entry) (l : Layout) (x : UInt64) (s : State) (fuel : Nat) :
    interpret codecCFG entry l x s fuel = source code entry l x s fuel :=
  Proofs.trace_eq _ _ Proofs.split_code entry l x s fuel

/-- All three entries, including invalid layouts and insufficient fuel. -/
theorem invoke_eq (entry : Entry) (l : Layout) (x : UInt64) (s : State) (fuel : Nat) :
    observe entry (interpret codecCFG entry l x s fuel) = invoke code entry l x s fuel := by
  rw [trace_eq, source_result]

/-- Equality also covers rejected packet lists, before any caller checks. -/
theorem runChecked_eq (raw : List Instr) (entry : Entry) (l : Layout)
    (x : UInt64) (s : State) (fuel : Nat) :
    runChecked raw entry l x s fuel = invokeChecked raw entry l x s fuel :=
  Proofs.runChecked_eq raw entry l x s fuel

/-- The regression path preserves the behavior of the edited packets. -/
theorem edits_trace_eq {p : List Instr} {g : Graph} (h : lowerEdits p = .ok g)
    (entry : Entry) (l : Layout) (x : UInt64) (s : State) (fuel : Nat) :
    interpret g entry l x s fuel = source p entry l x s fuel :=
  Proofs.trace_eq _ _ (Proofs.edits_split h) entry l x s fuel

/-- A successful mask packet changes at most one byte and appends five events.
The SF, ZF and PF reads are three distinct loads of the newly stored byte. -/
theorem pc59 {l : Layout} {r : Regs} {s : State} {out : Option Nat × (Regs × State)}
    (hr : fits r) (valid : l.valid = true) (stack : r.rsp = l.rsp)
    (h : targetStep codecCFG l 59 (r, s) = .ok out) :
    ∃ (byte : UInt8) (r' : Regs),
      s.bytes[l.scratch - s.base]?.join = some byte ∧
      let masked := byte.toNat &&& 127
      let reread := Event.mk .load .scratch l.scratch 1 masked
      out = (some 64, r', { s with
        bytes := s.bytes.setIfInBounds (l.scratch - s.base) (some masked.toUInt8)
        events := s.events ++ #[Event.mk .load .scratch l.scratch 1 byte.toNat,
          Event.mk .store .scratch l.scratch 1 masked, reread, reread, reread] }) :=
  Proofs.pc59 hr valid stack h

end Silmaril.Machine.Ghidra.Backends.Codec
