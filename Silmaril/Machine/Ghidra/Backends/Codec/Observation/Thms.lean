module

public import Silmaril.Machine.Ghidra.Backends.Codec.Observation.Defs
import Silmaril.Machine.Ghidra.Backends.Codec.Thms
import Silmaril.Proofs.Machine.Ghidra.Backends.Codec.Observation.Stack
import Silmaril.Proofs.Machine.Ghidra.Backends.Codec.Observation.Compose
import Silmaril.Proofs.Machine.Ghidra.Backends.Codec.Observation.Get
import Silmaril.Proofs.Machine.Ghidra.Backends.Codec.Observation.Packet

public section

namespace Silmaril.Machine.Ghidra.Backends.Codec.Observation

open Varint.Codec

theorem replace_iff (bytes : List UInt8) (i j : Instr) :
    replace? bytes i = some j ↔ bytes = maskBytes ∧ i = rawMask i.pc ∧ j = savedMask i.pc :=
  Proofs.replace_iff bytes i j

theorem address_eq {l : Layout} {r : Regs} (valid : l.valid = true) (stack : r.rsp = l.rsp) :
    address r = l.scratch :=
  Proofs.address_eq valid stack

/-- Even a partial backing array has a precise bounds test for scratch[0]. -/
theorem scratch_region (l : Layout) (r : Regs) (s : State) (k : Kind)
    (valid : l.valid = true) (stack : r.rsp = l.rsp) :
    region l s k (address r) 1 =
      if s.base ≤ l.scratch ∧ l.scratch < s.base + s.bytes.size then .ok .scratch
      else .error (.bounds k l.scratch 1) :=
  Proofs.scratch_region l r s k valid stack

/-- The initial registers have this RSP by definition. So does every
completed packet, including the interpreter's abstract return. -/
theorem stack_invariant (p : List Instr) (entry : Entry) (l : Layout) (x : UInt64)
    (s : State) (n : Nat) (row : Nat × Snapshot) (h : row ∈ (source p entry l x s n).trace) :
    l.valid = true ∧ row.2.1.rsp = l.rsp :=
  Proofs.stack_invariant p entry l x s n row h

/-- The uniform region policy and unchanged byte image make this read
repeatable, irrespective of the event prefix. -/
theorem store_read {l : Layout} {s t : State} {a v : Nat} (h : store l s a 1 v = .ok t) :
    ∃ tag, region l s .store a 1 = .ok tag ∧ ∀ history : Array Event,
      load l { t with events := history } a =
        .ok (v % 256, { t with events := history.push ⟨.load, tag, a, 1, v % 256⟩ }) :=
  Proofs.store_read h

/-- Exact outcomes, including first faults and all modeled registers and flags.
No success or layout premise is required. -/
theorem mask_outcomes (pc : Nat) (l : Layout) (r : Regs) (s : State) :
    (rawMask pc).step l r s = maskOutcome true pc l r s ∧
    (savedMask pc).step l r s = maskOutcome false pc l r s :=
  ⟨Proofs.raw_eq pc l r s, Proofs.saved_eq pc l r s⟩

/-- Unconditional specialization to the raw fixture at PC 59. -/
theorem pc59_outcome (l : Layout) (r : Regs) (s : State) :
    sourceStep code l 59 (r, s) = (maskOutcome true 59 l r s).map unpack := by
  rw [← (mask_outcomes 59 l r s).1]
  rfl

/-- Two-way equality after projecting only the fresh events of this packet. -/
theorem mask_step (pc : Nat) (l : Layout) (r : Regs) (s : State) :
    ((savedMask pc).step l r s).map unpack =
      (((rawMask pc).step l r s).map unpack).map
        (fun t => (t.1, update true s.events.size s.events t.2)) :=
  Proofs.mask_step pc l r s s.events

/-- The same packet at any marker, guarded by the bytes and the full lift. -/
theorem replace_step (bytes : List UInt8) (i j : Instr) (h : replace? bytes i = some j)
    (l : Layout) (r : Regs) (s : State) :
    (j.step l r s).map unpack = ((i.step l r s).map unpack).map
      (fun t => (t.1, update true s.events.size s.events t.2)) := by
  obtain ⟨_, hi, hj⟩ := (replace_iff bytes i j).mp h
  rw [hi, hj]
  exact mask_step i.pc l r s

/-- With the original observable the packets disagree exactly on success. -/
theorem raw_ne_saved (pc : Nat) (l : Layout) (r : Regs) (s : State) :
    (rawMask pc).step l r s ≠ (savedMask pc).step l r s ↔
      ∃ out, (savedMask pc).step l r s = .ok out :=
  Proofs.raw_ne_saved pc l r s

/-- Full equality after projecting the raw trace, including the trace
of completed packets before a fault or exhaustion. -/
theorem projected_eq (entry : Entry) (l : Layout) (x : UInt64) (s : State) (n : Nat) :
    projected entry l x s n = source savedCode entry l x s n :=
  Proofs.projected_eq entry l x s n

/-- The checked fixture's shared Lean graph has the same projection. -/
theorem graph_projected (entry : Entry) (l : Layout) (x : UInt64) (s : State) (n : Nat) :
    let raw := interpret codecCFG entry l x s n
    projectFrom s.events.size s.events raw.result raw.trace = source savedCode entry l x s n := by
  rw [trace_eq]
  exact projected_eq entry l x s n

theorem projected_invoke (entry : Entry) (l : Layout) (x : UInt64) (s : State) (n : Nat) :
    observe entry (projected entry l x s n) = invoke savedCode entry l x s n := by
  rw [projected_eq, source_result]

/-- Same post-registers, byte image, PCs and first fault throughout. -/
theorem same_frames (entry : Entry) (l : Layout) (x : UInt64) (s : State) (n : Nat) :
    frames (source savedCode entry l x s n) = frames (source code entry l x s n) :=
  Proofs.same_frames entry l x s n

theorem fault_iff (entry : Entry) (l : Layout) (x : UInt64) (s : State) (n : Nat) (e : Fault) :
    invoke savedCode entry l x s n = .error e ↔ invoke code entry l x s n = .error e :=
  Proofs.fault_iff entry l x s n e

/-- Raw trace equality fails after the first completed mask even if the
enclosing invocation faults or runs out of fuel later. -/
theorem raw_trace_iff (entry : Entry) (l : Layout) (x : UInt64) (s : State) (n : Nat) :
    let raw := source code entry l x s n
    (source savedCode entry l x s n).trace = raw.trace ↔ masks raw.trace = 0 :=
  Proofs.raw_trace_iff entry l x s n

/-- For a returned run, the caller prefix survives and the original logs
agree exactly when no mask completed. -/
theorem event_gap (entry : Entry) (l : Layout) (x : UInt64) (s : State) (n : Nat)
    {t : Snapshot} (h : (source code entry l x s n).result = .ok t) :
    let k := masks (source code entry l x s n).trace
    ∃ suffix : Array Event,
      (source savedCode entry l x s n).result = .ok (withLog t (s.events ++ suffix)) ∧
      t.2.events.size = (s.events ++ suffix).size + 3 * k ∧
      (t.2.events = s.events ++ suffix ↔ k = 0) :=
  Proofs.event_gap entry l x s n h

/-- Get cannot reach the replacement, even on faulting or exhausted runs. -/
theorem get_intact (l : Layout) (x : UInt64) (s : State) (n : Nat) :
    source savedCode .get l x s n = source code .get l x s n :=
  Proofs.get_intact l x s n

end Silmaril.Machine.Ghidra.Backends.Codec.Observation
