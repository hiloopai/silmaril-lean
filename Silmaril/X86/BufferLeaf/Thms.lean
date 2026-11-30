module

public import Silmaril.X86.BufferLeaf.Defs
import Silmaril.Proofs.X86.BufferLeaf.Sound

@[expose] public section

namespace Silmaril.X86.BufferLeaf

theorem ReturnsWithAccesses.returns {exit : Word} {m t : MState} {accesses : List MemEvent.Event}
    (h : ReturnsWithAccesses exit m t accesses) : Ext.Returns exit m t :=
  Silmaril.Proofs.X86.BufferLeaf.returns h

/-- Reversing the little-endian packed word gives the big-endian result. -/
theorem byteSwap_pack (a b c d : Byte) :
    Ext.byteSwap32 (packBE d c b a) = packBE a b c d :=
  Silmaril.Proofs.X86.BufferLeaf.swap_pack a b c d

/-- A little-endian store of the reversed word gives the big-endian bytes. -/
theorem leBytes_byteSwap (v : BitVec 32) :
    Ext.leBytes ((Ext.byteSwap32 v).setWidth 64) 4 = unpackBE v :=
  Silmaril.Proofs.X86.BufferLeaf.store_bytes v

/-- Kernel reduction of the checker suffices to obtain the selected contract. -/
theorem check_sound {rule : Rule} {entry : Word} {code : List Byte}
    (accepted : check rule code = true) : Correct rule entry code :=
  Silmaril.Proofs.X86.BufferLeaf.check_sound accepted

/-- Check a downstream function or fallthrough region independently of its provenance. -/
theorem checkObject_sound {rule : Rule} {obj : Object} (accepted : checkObject rule obj = true) :
    ObjectCorrect rule obj :=
  Silmaril.Proofs.X86.BufferLeaf.checkObject_sound accepted

end Silmaril.X86.BufferLeaf
