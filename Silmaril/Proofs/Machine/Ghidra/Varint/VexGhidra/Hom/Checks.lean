module
import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Thms
meta import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Defs

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom

private def sample : List Node :=
  [⟨0,1,.set 7⟩, ⟨1,1,.store⟩, ⟨2,1,.load⟩, ⟨3,1,.add 1⟩,
   ⟨4,1,.branch 6⟩, ⟨5,1,.jump 0⟩, ⟨6,1,.advance 8⟩, ⟨7,1,.wideStore⟩, ⟨8,1,.ret⟩]

#guard toCodec (sample.map Node.vex) == some (sample.map Node.codec)
#guard toVex (sample.map Node.codec) == some (sample.map Node.vex)
#guard (toVex [⟨0,1,[.STORE_RAM .RSI .AL]⟩]).isNone
#guard (toCodec [{ (Node.mk 0 1 .load).vex with types := [64,64,64] }]).isNone
#guard (toVex [(Node.mk 0 1 (.jump (2^64))).codec]).isNone

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
