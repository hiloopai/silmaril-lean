module

public import Silmaril.X86.Datatype.Packed.Defs
import Silmaril.Prelude.PackedNat.Thms

public section

namespace Silmaril.Proofs.X86.Datatype.Packed

open Silmaril.X86.Datatype

variable {bits width : Nat} (p : Packed bits width)

theorem get_eq_extract (x : BitVec bits) (i : p.Index) :
    p.get x i = x.extractLsb' (i.val * width) width := by
  apply BitVec.eq_of_toNat_eq
  simp only [Packed.get, PackedNat.toNat_toBitVec, PackedNat.val_getLane, PackedNat.val_ofBitVec,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mul_comm]

theorem get_put (x : BitVec bits) (i : p.Index) (y : BitVec width) :
    p.get (p.put x i y) i = y := by
  rw [Packed.get, Packed.put, PackedNat.ofBitVec_toBitVec, PackedNat.getLane_setLane_self,
    ← PackedNat.val_ofBitVec y, PackedNat.ofNatWrap_val, PackedNat.toBitVec_ofBitVec]

theorem get_put_ne (x : BitVec bits) {i j : p.Index} (h : i ≠ j) (y : BitVec width) :
    p.get (p.put x i y) j = p.get x j := by
  rw [Packed.get, Packed.put, PackedNat.ofBitVec_toBitVec,
    PackedNat.getLane_setLane_of_ne _ _ (Fin.val_ne_of_ne h)]
  rfl

theorem ext {x y : BitVec bits} (h : ∀ i, p.get x i = p.get y i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hi : k / width < bits / width := (Nat.div_lt_iff_lt_mul p.positive).2 (by
    rwa [Nat.div_mul_cancel p.divides])
  have he := congrArg (fun v : BitVec width => v.getLsbD (k % width)) (h ⟨k / width, hi⟩)
  simpa only [get_eq_extract, BitVec.getLsbD_extractLsb', Nat.mod_lt k p.positive,
    decide_true, Bool.true_and, Nat.div_add_mod'] using he

theorem get_pack (f : p.Index → BitVec width) (i : p.Index) : p.get (p.pack f) i = f i := by
  have aux (is : List p.Index) (h : i ∈ is) :
      p.get (is.foldr (fun j x => p.put x j (f j)) 0) i = f i := by
    induction is with
    | nil => simp at h
    | cons j js ih =>
      rw [List.foldr_cons]
      by_cases hj : j = i
      · subst j
        apply get_put
      · rw [get_put_ne p _ hj]
        exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm hj))
  exact aux _ (List.mem_finRange i)

end Silmaril.Proofs.X86.Datatype.Packed
