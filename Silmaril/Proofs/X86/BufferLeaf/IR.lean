module

public import Silmaril.X86.BufferLeaf.IR.Defs
import Silmaril.X86.BufferLeaf.Thms

public section

namespace Silmaril.Proofs.X86.BufferLeaf

open Silmaril.X86.BufferLeaf Silmaril.X86.BufferLeaf.IR

theorem recipe_sound (r : Rule) : Implements (recipe r) r := by
  intro buf arg
  cases r
  · exact congrArg Outcome.result (byteSwap_pack (buf 0) (buf 1) (buf 2) (buf 3))
  · exact congrArg Outcome.store (leBytes_byteSwap arg)

private theorem shiftOrPack (a b c d : BitVec 8) :
    (a.setWidth 32 <<< 24) ||| (b.setWidth 32 <<< 16) ||| (c.setWidth 32 <<< 8) |||
      d.setWidth 32 = packBE a b c d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [packBE, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp)
  omega

theorem shiftOrGet_sound : Implements shiftOrGet .get4 := by
  intro buf _
  exact congrArg Outcome.result (shiftOrPack (buf 0) (buf 1) (buf 2) (buf 3))

end Silmaril.Proofs.X86.BufferLeaf
