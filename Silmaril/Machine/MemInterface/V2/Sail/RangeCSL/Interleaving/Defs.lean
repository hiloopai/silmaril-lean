module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Execution.Thms

/-! # SC byte loops with intervening changes outside the caller's ownership -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Interleaving

open Silmaril.X86.MemoryModel.Tso V2.X86

abbrev Owned := Silmaril.SSA.RangeCSL.Heap (Option Byte)

/-- An environment segment may change any locations outside the resource. -/
def Same (h : Owned) (s u : Mem) : Prop :=
  ∀ x, h.get x ≠ none → s x = u x

/-- The requests and observations of Bulk.SC.iteration, allowing other
steps before the load and between load and store. The loaded byte stays
in the issuer's register. -/
def iteration {T : Type} (t : T) (c : Bulk.Call) (h : Owned) (i : Nat) (s u : Mem) : Prop :=
  ∃ a z : Mem, ∃ b : Byte, Same h s a ∧
    (match c.op.source with
     | none => (c.op.input some).get a i = some b
     | some x => Control.sc t
         (.read 1 0 ⟨readAcc, BitVec.ofNat 64 (x+i), ()⟩)
         (.ok ⟨fun _ => UInt8.ofBitVec b, Fin.elim0⟩) (.load t (x+i) [b]) a a) ∧
    Same h a z ∧
    Control.sc t (.write 1 0 ⟨writeAcc, BitVec.ofNat 64 (c.dst+i), ()⟩
      (fun _ => UInt8.ofBitVec b) Fin.elim0) (.ok ()) (.store t (c.dst+i) [b]) z u

def execution {T : Type} (t : T) (c : Bulk.Call) (h : Owned) (s u : Mem) : Prop :=
  ∃ z, Bulk.Chain (iteration t c h) ((c.op.input some).backward c.dst) 0 c.count s z ∧
    Same h z u

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Interleaving
