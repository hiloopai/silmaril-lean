module

public import Silmaril.Logic.Lem.Library.Strings.Defs
public import Silmaril.Logic.Lem.Library.Numbers.Thms
public import Silmaril.Logic.Lem.Library.Lists.Extra.Thms
import Silmaril.Proofs.Logic.Lem.Library.Strings.Decimal

/-! # Character representation and exact decimal conversion -/

public section
namespace Silmaril.Logic.Lem.Library.Strings
open Core

variable (base : TypeModel)

/-- The HOL4 representation predicate and the two directions of char_BIJ. -/
theorem ord_bound (c : UInt8) : Nat.lt ((ord base).value c) 256 := c.toNat_lt

theorem chr_ord (c : UInt8) : (chr base).value ((ord base).value c) = c :=
  UInt8.ofNat_toNat

theorem ord_chr_iff (n : Nat) : (ord base).value ((chr base).value n) = n ↔ n < 256 := by
  change n % 256 = n ↔ n < 256
  omega

/-- Isabelle String.char_of has eight Boolean fields in low-bit-first order. -/
theorem char_of_bit (n : Nat) (i : Fin 8) :
    (UInt8.toBitVec ((chr base).value n)).getLsbD i = n.testBit i := by
  change (BitVec.ofNat 8 n).getLsbD i = _
  rw [BitVec.getLsbD_ofNat]; simp [i.isLt]

theorem of_char_of (n : Nat) : (ord base).value ((chr base).value n) = n % 256 := rfl

/-- All recursive calls to chr by the decimal helpers are in the HOL4 domain. -/
theorem digit_code (n : Nat) : (ord base).value (digit n) = n % 10 + 48 :=
  (ord_chr_iff base _).mpr (by omega)

theorem digits_eq (n : Nat) (acc : List UInt8) (h : n ≠ 0) :
    digits n acc = numToDecString n ++ acc :=
  Proofs.helper n acc h

/-- The source's special zero case is essential to agreement with HOL4. -/
theorem decimal_eq (n : Nat) : decimal n = numToDecString n := Proofs.decimal_eq n

theorem fromNat_eq : (fromNat base).value = numToDecString := funext decimal_eq

theorem fromNatural_eq : (fromNatural base).value = numToDecString := funext decimal_eq

theorem readDecimal (n : Nat) : Numbers.toNum (decimal n) = n := Proofs.readDecimal n

/-- SUB (s,n) and List.nth agree with List_extra.nth at every valid byte offset. -/
theorem nth_eq (bad : UInt8) (s : List UInt8) (n : Nat) (h : n < s.length) :
    Lists.Extra.nth bad (Scalar.External.toCharList.meaning base Fin.elim0 s) n = s[n] :=
  Lists.Extra.nth_eq bad s n h

end Silmaril.Logic.Lem.Library.Strings
