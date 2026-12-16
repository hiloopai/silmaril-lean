module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.IndependentThms

/-! Total translation of the existing normalized call p-code dialect to wrapped IRSBs. -/

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls
open Calls

def toVex (ps : List (Code Terminal)) : List Block := ps.map (expand ∘ encode)

theorem reverse_correct (l : Codec.Layout) (ps : List (Code Terminal)) :
    Calls.execute l (toVex ps) = Independent.execute l ps :=
  (Independent.execute_encoded l ps).symm

theorem decode_toVex (ps : List (Code Terminal)) :
    (toVex ps).mapM decodeRaw = some ps :=
  (program_image _ _).mpr rfl

theorem toVex_decode (bs : List Block) (ps : List (Code Terminal))
    (h : bs.mapM decodeRaw = some ps) : toVex ps = bs :=
  (program_image _ _).mp h

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls
