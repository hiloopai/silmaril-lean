module

public import ShortVeir.Path
public import ShortVeir.Memory
import all Veir.Dialects.Arith.OpInfo
import all Veir.Dialects.Cf.OpInfo
import all Veir.Dialects.LLVM.OpInfo
import all Veir.Interpreter.RuntimeValue.Conforms
import all Veir.Data.LLVM.Int.Basic
import all Veir.Interpreter.Interp
import all Veir.IR.Attribute
import all Veir.IR.Basic
import all Veir.Data.Pointer.Basic
import all Veir.Interpreter.Memory
import all Veir.GlobalOpInfo

@[expose] public section
namespace ShortVeir
open Veir

def inputs (pc x : Nat) : Values :=
  #[word 64 pc, word 64 x, word 64 16, word 64 32, word 64 72,
    word 64 0, word 64 80, word 64 65536, word 64 65632]

def bv {w : Nat} (v : BitVec w) : RuntimeValue := .int w (.val v)
def f8 (b : Bool) := (BitVec.ofBool b).setWidth 8
def cmpLe (v k : Nat) :=
  let x := BitVec.ofNat 64 v
  let k := BitVec.ofNat 64 k
  let cf := f8 (x.ult k)
  let zf := f8 (x - k == 0)
  bv (BitVec.ofBool (f8 ((cf ||| zf) != 0) != 0))

theorem below (x k : Nat) (h : x ≤ k) (hk : k < 2^64) : cmpLe x k = word 1 1 := by
  by_cases e : x = k
  · subst x
    simp [cmpLe, f8, bv, word, BitVec.ult]
  have hu : (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 k) = true := by
    simp [BitVec.ult, Nat.mod_eq_of_lt (show x < 2^64 by omega), Nat.mod_eq_of_lt hk]
    omega
  unfold cmpLe
  dsimp only
  rw [hu]
  cases (BitVec.ofNat 64 x - BitVec.ofNat 64 k == 0) <;> rfl

theorem above (x : Nat) (h : 128 ≤ x) (hx : x < 16384) : cmpLe x 127 = word 1 0 := by
  have hu : (BitVec.ofNat 64 x).ult 127 = false := by
    simp [BitVec.ult, Nat.mod_eq_of_lt (show x < 2^64 by omega)]
    omega
  have hz : (BitVec.ofNat 64 x - 127 == 0) = false := by
    simp [BitVec.toNat_eq, BitVec.toNat_sub]
    omega
  change bv (BitVec.ofBool (f8 ((f8 ((BitVec.ofNat 64 x).ult 127) |||
    f8 (BitVec.ofNat 64 x - 127 == 0)) != 0) != 0)) = _
  rw [hu, hz]
  rfl

theorem digit (x : Nat) : BitVec.ofNat 8 x &&& 127#8 = BitVec.ofNat 8 (x % 128) := by
  apply BitVec.eq_of_toNat_eq
  have h (u : Nat) : u &&& 127 = u % 128 := Nat.and_two_pow_sub_one_eq_mod u 7
  simp [h]
  omega

theorem lead (x : Nat) (hx : x < 16384) :
    BitVec.setWidth 8 (BitVec.ofNat 64 x >>> (7 : Nat)) ||| 128#8 =
      BitVec.ofNat 8 (128 + x / 128) := by
  apply BitVec.eq_of_toNat_eq
  have h : x / 128 ||| 128 = x / 128 + 128 :=
    Nat.or_two_pow_eq_add_of_lt (n := 7) (by omega)
  simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show x < 2^64 by omega),
    Nat.mod_eq_of_lt (show x / 128 < 256 by omega), h]
  omega

theorem signLow (a : UInt8) (w : Nat) (hw : w = 32 ∨ w = 64) :
    (BitVec.signExtend w a.toBitVec).setWidth 8 = a.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have := a.toNat_lt
  rcases hw with rfl | rfl <;> simp [BitVec.toNat_signExtend] <;> split <;> omega

theorem positive (a : UInt8) (w : Nat) (ha : a.toNat < 128) :
    BitVec.signExtend w a.toBitVec = BitVec.ofNat w a.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_signExtend, BitVec.msb_eq_decide, show ¬128 ≤ a.toNat by omega]

theorem sign (a : UInt8) : a.toBitVec.slt 0#8 = decide (128 ≤ a.toNat) := by
  have := a.toNat_lt
  simp [BitVec.slt, BitVec.toInt_eq_toNat_cond]
  split <;> omega

private theorem combine (a b : Nat) (h : b < 128) :
    ((a * 128) &&& 16256) ||| b = a % 128 * 128 + b := by
  change (a * 2^7 &&& (2^7 - 1) * 2^7) ||| b = a % 2^7 * 2^7 + b
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_and_distrib,
    Nat.and_two_pow_sub_one_eq_mod, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt (i := 7) h]

theorem merge (a b : UInt8) (ha : 128 ≤ a.toNat) (hb : b.toNat < 128) :
    (BitVec.setWidth 64 (a.toBitVec.setWidth 32 <<< (7 : Nat)) &&& 16256#64) |||
      (BitVec.signExtend 32 b.toBitVec).setWidth 64 =
      BitVec.ofNat 64 ((a.toNat - 128) * 128 + b.toNat) := by
  have := a.toNat_lt
  rw [positive b 32 hb]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show a.toNat * 128 < 4294967296 by omega),
    Nat.mod_eq_of_lt (show a.toNat * 128 < 18446744073709551616 by omega), combine _ _ hb]
  omega

def event (k tag p n v : Nat) : Values :=
  #[word 64 k, word 64 tag, word 64 p, word 64 n, word 64 v]

end ShortVeir
