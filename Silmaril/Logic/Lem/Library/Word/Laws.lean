module

public import Silmaril.Logic.Lem.Library.Word.Operations
import Silmaril.Proofs.Logic.Lem.Library.Word.Operations

/-! # Arithmetic and positional equations for the word primitives -/

public section
namespace Silmaril.Logic.Lem.Library.Word

variable {w v : Nat}

theorem signed_value (x : BitVec w) :
    x.toInt = if x.msb then (x.toNat : Int) - (2^w : Nat) else (x.toNat : Int) :=
  BitVec.toInt_eq_msb_cond x

theorem from_integer (i : Int) :
    (BitVec.ofInt w i).toNat = (i % (2^w : Nat)).toNat ∧
      (BitVec.ofInt w i).toInt = i.bmod (2^w) :=
  ⟨BitVec.toNat_ofInt i, BitVec.toInt_ofInt i⟩

theorem Arithmetic.correct (op : Arithmetic) (x y : BitVec w) : op.run x y = op.spec x y :=
  Proofs.arithmetic op x y

theorem hol_quot (x y : BitVec w) : holQuot x y = Arithmetic.signedDivide.run x y := by
  rw [Arithmetic.run, BitVec.sdiv_eq, holQuot]
  cases x.msb <;> cases y.msb <;> rfl

/-- HOL4's four branches and Isabelle's truncated signed division agree,
including minimum signed value divided by minus one and division by zero. -/
theorem quotient_agreement (x y : BitVec w) :
    holQuot x y = BitVec.ofInt w (x.toInt.tdiv y.toInt) :=
  (hol_quot x y).trans (Arithmetic.signedDivide.correct x y)

theorem division_zero (x : BitVec w) :
    Arithmetic.unsignedDivide.run x 0 = 0 ∧ Arithmetic.signedDivide.run x 0 = 0 ∧
      Arithmetic.modulo.run x 0 = x :=
  ⟨BitVec.udiv_zero, BitVec.sdiv_zero, BitVec.umod_zero⟩

theorem Compare.correct (op : Compare) (x y : BitVec w) :
    op.run x y = match op with
      | .signedLess => decide (x.toInt < y.toInt)
      | .signedLessEq => decide (x.toInt ≤ y.toInt)
      | .unsignedLess => decide (x.toNat < y.toNat)
      | .unsignedLessEq => decide (x.toNat ≤ y.toNat) := by
  cases op <;> rfl

theorem LogicOp.bit (op : LogicOp) (x y : BitVec w) (i : Nat) :
    (op.run x y).getLsbD i = match op with
      | .land => x.getLsbD i && y.getLsbD i
      | .lor => x.getLsbD i || y.getLsbD i
      | .lxor => x.getLsbD i ^^ y.getLsbD i := by
  cases op <;> simp [run]

theorem Shift.bit (op : Shift) (x : BitVec w) (k i : Nat) (hi : i < w) :
    (op.run x k).getLsbD i = match op with
      | .left => !decide (i < k) && x.getLsbD (i-k)
      | .right => x.getLsbD (k+i)
      | .arithmetic => if k+i < w then x.getLsbD (k+i) else x.msb :=
  Proofs.shift_bit op x k i hi

/-- The comparison includes zero width and counts at or above the width. -/
theorem Shift.right_eq_iff (x : BitVec w) (k : Nat) :
    Shift.arithmetic.run x k = Shift.right.run x k ↔ k = 0 ∨ x.msb = false :=
  Proofs.right_shifts x k

theorem length_toBl (x : BitVec w) : (toBl x).length = w := by simp [toBl]

theorem ofBl_bit (bs : List Bool) (i : Nat) :
    (ofBl w bs).getLsbD i = (decide (i < w) && bs.reverse.getD i false) := by
  rw [ofBl, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]

theorem tabulate_bit (w : Nat) (f : Nat → Bool) {i : Nat} (hi : i < w) :
    (tabulate w f).getLsbD i = f i :=
  Proofs.tabulate_bit w f hi

theorem ofBl_toBl (x : BitVec w) : ofBl w (toBl x) = x := by
  unfold ofBl toBl; rw [List.reverse_reverse]
  exact BitVec.eq_of_getLsbD_eq fun _ lt => tabulate_bit w x.getLsbD lt

theorem setBit_bit (x : BitVec w) (i : Nat) (b : Bool) (j : Nat) (hj : j < w) :
    (setBit x i b).getLsbD j = if i = j then b else x.getLsbD j :=
  tabulate_bit w _ hj

theorem setBit_outside (x : BitVec w) (i : Nat) (b : Bool) (hi : w ≤ i) : setBit x i b = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj; rw [setBit_bit x i b j hj, ite_eq_right (by omega)]

theorem concat_bit (n : Nat) (x : BitVec w) (y : BitVec v) (i : Nat) :
    (concat n x y).getLsbD i =
      (decide (i < n) && if i < v then y.getLsbD i else x.getLsbD (i-v)) := by
  rw [concat, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]

theorem hol_extract_bit (c : HolIndex) (n lo hi : Nat) (x : BitVec w) (i : Nat) :
    ((Backend.hol c).extract n lo hi x).getLsbD i =
      (decide (i < n) && decide (lo+i ≤ hi) && x.getLsbD (lo+i)) :=
  Proofs.hol_extract c n lo hi x i

theorem isabelle_extract_bit (n lo hi : Nat) (x : BitVec w) (i : Nat) :
    (Backend.isabelle.extract n lo hi x).getLsbD i = (decide (i < n) && x.getLsbD (lo+i)) :=
  BitVec.getLsbD_extractLsb' lo n x i

theorem extract_same (b : Backend) (lo hi : Nat) (h : lo ≤ hi) (x : BitVec w) :
    b.extract (hi-lo+1) lo hi x = x.extractLsb hi lo :=
  Proofs.extract_same b lo hi h x

theorem vector_extract (b : Backend) {T : Core.TypeModel} {F : Core.Fragment}
    {M : @Core.Model (Numeric.Vector.types T) F} {n d : Nat} {Γ : Core.Ctx n d}
    (V : @Pattern.Includes (Numeric.Vector.types T) _ _ M (Numeric.Vector.model T))
    (δ : Core.TyEnv n) (ρ : @Core.Env _ _ (Numeric.Vector.types T) δ Γ)
    (x : BitVec w) (lo hi : Nat) (ordered : lo ≤ hi) (inside : hi < w) :
    letI := Numeric.Vector.types T
    ((Numeric.Word.extract lo hi ordered inside).map V.hom).eval M δ ρ (Numeric.Word.bits x) =
      Numeric.Word.bits (b.extract (hi-lo+1) lo hi x) := by
  rw [extract_same b lo hi ordered]
  exact Numeric.Word.eval_extract V δ ρ x lo hi ordered inside

theorem hol_update_bit (c : HolIndex) (x : BitVec w) (lo hi : Nat) (y : BitVec v)
    (i : Nat) (lt : i < w) :
    ((Backend.hol c).update x lo hi y).getLsbD i =
      if lo ≤ i ∧ i ≤ hi then c.read y (i-lo) else x.getLsbD i :=
  tabulate_bit w _ lt

/-- Lem.word_update splices the whole replacement into the bit list. -/
theorem isabelle_update_bit (x : BitVec w) (lo hi : Nat) (y : BitVec v) (i : Nat) (lt : i < w) :
    (Backend.isabelle.update x lo hi y).getLsbD i =
      if i < lo then x.getLsbD i
      else if i < lo+v then y.getLsbD (i-lo) else x.getLsbD (hi+1+(i-lo-v)) :=
  Proofs.isabelle_update_bit x lo hi y i lt

/-- Agreement whenever the same number of field and replacement bits are visible. -/
theorem update_visible (c : HolIndex) (lo hi : Nat) (pos : 0 < v)
    (matchWidth : min v (w-lo) = min (hi+1-lo) (w-lo)) (x : BitVec w) (y : BitVec v) :
    (Backend.hol c).update x lo hi y = Backend.isabelle.update x lo hi y :=
  Proofs.update_visible c lo hi pos matchWidth x y

theorem update_same (c : HolIndex) (x : BitVec w) (lo hi : Nat) (y : BitVec v)
    (order : lo ≤ hi) (upper : hi < w) (size : v = hi-lo+1) :
    (Backend.hol c).update x lo hi y = Backend.isabelle.update x lo hi y :=
  update_visible c lo hi (by omega) (by omega) x y

end Silmaril.Logic.Lem.Library.Word
