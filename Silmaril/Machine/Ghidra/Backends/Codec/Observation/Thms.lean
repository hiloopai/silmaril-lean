module

public import Silmaril.Machine.Ghidra.Backends.Codec.Observation.Defs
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

/-- Two-way equality after projecting only the fresh events of this packet. -/
theorem mask_step (pc : Nat) (l : Layout) (r : Regs) (s : State) :
    ((savedMask pc).step l r s).map unpack =
      (((rawMask pc).step l r s).map unpack).map
        (fun t => (t.1, update true s.events.size s.events t.2)) :=
  Proofs.mask_step pc l r s s.events

/-- With the original observable the packets disagree exactly on success. -/
theorem raw_ne_saved (pc : Nat) (l : Layout) (r : Regs) (s : State) :
    (rawMask pc).step l r s ≠ (savedMask pc).step l r s ↔
      ∃ out, (savedMask pc).step l r s = .ok out :=
  Proofs.raw_ne_saved pc l r s

end Silmaril.Machine.Ghidra.Backends.Codec.Observation
