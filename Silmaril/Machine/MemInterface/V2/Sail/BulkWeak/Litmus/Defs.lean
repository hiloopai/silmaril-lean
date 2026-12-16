module

public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Defs

/-! # One peer read between the two stores of a fill -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Litmus

open Silmaril.X86.MemoryModel.Tso V2.X86

def zero : Mem := fun _ => some 0

def fill : Bulk.Call := ⟨1, .memset 1, 2⟩

def done : Mem := Bulk.paint (fill.op.input some) 1 0 2 zero

/-- One two-byte request by the peer. The reply is neither endpoint. -/
def mixed {S : Type} (H : Handler Bool S) : S → S → Prop :=
  H true (.read 2 0 ⟨readAcc, 1, ()⟩)
    (.ok ⟨fun i => if i.val = 0 then 1 else 0, Fin.elim0⟩) (.load true 1 [1,0])

def exposed {S : Type} (H : Handler Bool S) (s u : S) : Prop :=
  ∃ a b, Write H false 1 1 s a ∧ mixed H a b ∧ Write H false 2 1 b u

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Litmus
