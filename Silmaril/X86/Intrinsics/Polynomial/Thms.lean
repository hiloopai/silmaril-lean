module

public import Silmaril.X86.Intrinsics.Polynomial.Defs
public import Silmaril.X86.Intrinsics.Permute.Thms

public section

namespace Silmaril.X86.Intrinsics.Polynomial

theorem affineByte_bit (matrix : BitVec 64) (bias x : BitVec 8) (j : Fin 8) :
    (affineByte matrix bias x).getLsbD j.val =
      ((matrix.extractLsb' (8 * (7 - j.val)) 8 &&& x).cpop.getLsbD 0 != bias.getLsbD j.val) :=
  maskBits_get _ j

theorem clmulBlock_imm {a b : BitVec 8} (h₀ : a.getLsbD 0 = b.getLsbD 0)
    (h₄ : a.getLsbD 4 = b.getLsbD 4) (x y : BitVec 128) :
    clmulBlock a x y = clmulBlock b x y := by
  simp only [clmulBlock, h₀, h₄]

theorem get_clmul (w : Width) (imm : BitVec 8) (x y : BitVec w.bits) (i : (blocks w).Index) :
    (blocks w).get (clmul w imm x y) i =
      clmulBlock imm ((blocks w).get x i) ((blocks w).get y i) :=
  (blocks w).get_pack _ i

theorem clmul_frame (w : Width) (imm : BitVec 8) (x y : BitVec w.bits)
    (i j : (blocks w).Index) (h : i ≠ j) (a b : BitVec 128) :
    (blocks w).get (clmul w imm ((blocks w).put x i a) ((blocks w).put y i b)) j =
      (blocks w).get (clmul w imm x y) j := by
  simp only [get_clmul, Datatype.Packed.get_put_ne _ _ h]

end Silmaril.X86.Intrinsics.Polynomial
