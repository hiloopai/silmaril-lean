module

public import Silmaril.Elf.CAbi.Records.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Elf.CAbi.Records

open Silmaril.Elf.CAbi.Records

private theorem u8Bound (value : UInt8) : value.toNat < 256 := by
  have h := UInt8.toNat_lt value
  have hp : (2 : Nat) ^ 8 = 256 := by decide
  simpa [hp] using h

private theorem u32Bound (value : UInt32) : value.toNat < 2 ^ 32 := UInt32.toNat_lt value

private theorem u64Bound (value : UInt64) : value.toNat < 2 ^ 64 := UInt64.toNat_lt value

theorem stInfoBinding_set (value binding : UInt8) :
    stInfoBinding (setStInfoBinding value binding) = UInt8.ofNat (binding.toNat % 16) := by
  apply (UInt8.toNat_inj).mp
  simp [stInfoBinding, setStInfoBinding, UInt8.ofNat]
  simp only [UInt8.toNat_ofNat]
  have hp : (2 : Nat) ^ 8 = 256 := by decide
  rw [hp]
  change (((binding.toNat % 16) * 16 + value.toNat % 16) % 256 / 16) % 256 =
    (binding.toNat % 16) % 256
  have hb : binding.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hv : value.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hsum : binding.toNat % 16 * 16 + value.toNat % 16 < 256 := by omega
  have hquot : (binding.toNat % 16 * 16 + value.toNat % 16) / 16 < 16 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 (by omega)
  rw [Nat.mod_eq_of_lt hsum,
    Nat.mod_eq_of_lt (Nat.lt_trans hquot (by decide : 16 < 256)),
    Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide : 16 < 256))]
  omega

theorem stInfoType_set (value typ : UInt8) :
    stInfoType (setStInfoType value typ) = UInt8.ofNat (typ.toNat % 16) := by
  apply (UInt8.toNat_inj).mp
  simp [stInfoType, setStInfoType, UInt8.ofNat]
  simp only [UInt8.toNat_ofNat]
  have hp : (2 : Nat) ^ 8 = 256 := by decide
  rw [hp]
  change (((value.toNat / 16) * 16 + typ.toNat % 16) % 256 % 16) % 256 =
    (typ.toNat % 16) % 256
  have hv : value.toNat / 16 < 16 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 (by
    have h := u8Bound value
    omega)
  have ht : typ.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hsum : value.toNat / 16 * 16 + typ.toNat % 16 < 256 := by omega
  rw [Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt (Nat.lt_trans ht (by decide : 16 < 256))]
  omega

theorem stOtherVisibility_set (value visibility : UInt8) :
    stOtherVisibility (setStOtherVisibility value visibility) =
      UInt8.ofNat (visibility.toNat % 4) := by
  apply (UInt8.toNat_inj).mp
  simp [stOtherVisibility, setStOtherVisibility, UInt8.ofNat]
  simp only [UInt8.toNat_ofNat]
  have hp : (2 : Nat) ^ 8 = 256 := by decide
  rw [hp]
  change (((value.toNat / 4) * 4 + visibility.toNat % 4) % 256 % 4) % 256 =
    (visibility.toNat % 4) % 256
  have hv : value.toNat / 4 < 64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 (by
    have h := u8Bound value
    omega)
  have ht : visibility.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
  have hsum : value.toNat / 4 * 4 + visibility.toNat % 4 < 256 := by omega
  rw [Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt (Nat.lt_trans ht (by decide : 4 < 256))]
  omega

theorem setStInfoBinding_stInfoType (value binding : UInt8) :
    stInfoType (setStInfoBinding value binding) = stInfoType value := by
  apply (UInt8.toNat_inj).mp
  simp [stInfoType, setStInfoBinding, UInt8.ofNat]
  simp only [UInt8.toNat_ofNat]
  have hp : (2 : Nat) ^ 8 = 256 := by decide
  rw [hp]
  change (((binding.toNat % 16) * 16 + value.toNat % 16) % 256 % 16) % 256 =
    (value.toNat % 16) % 256
  have hb : binding.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hv : value.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hsum : binding.toNat % 16 * 16 + value.toNat % 16 < 256 := by omega
  rw [Nat.mod_eq_of_lt hsum,
    Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide : 16 < 256))]
  omega

theorem setStInfoType_stInfoBinding (value typ : UInt8) :
    stInfoBinding (setStInfoType value typ) = stInfoBinding value := by
  apply (UInt8.toNat_inj).mp
  simp [stInfoBinding, setStInfoType, UInt8.ofNat]
  simp only [UInt8.toNat_ofNat]
  have hp : (2 : Nat) ^ 8 = 256 := by decide
  rw [hp]
  change (((value.toNat / 16) * 16 + typ.toNat % 16) % 256 / 16) % 256 =
    (value.toNat / 16) % 256
  have hv : value.toNat / 16 < 16 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 (by
    have h := u8Bound value
    omega)
  have ht : typ.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hsum : value.toNat / 16 * 16 + typ.toNat % 16 < 256 := by omega
  rw [Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide : 16 < 256))]
  omega

theorem setStOtherVisibility_high (value visibility : UInt8) :
    (setStOtherVisibility value visibility).toNat / 4 = value.toNat / 4 := by
  simp [setStOtherVisibility, UInt8.ofNat]
  simp only [UInt8.toNat_ofNat]
  have hp : (2 : Nat) ^ 8 = 256 := by decide
  rw [hp]
  change ((value.toNat / 4 * 4 + visibility.toNat % 4) % 256) / 4 = value.toNat / 4
  have hv : value.toNat / 4 < 64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 (by
    have h := u8Bound value
    omega)
  have ht : visibility.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
  have hsum : value.toNat / 4 * 4 + visibility.toNat % 4 < 256 := by omega
  rw [Nat.mod_eq_of_lt hsum]
  omega

theorem rInfoSymbol_join (symbol typ : UInt32) :
    rInfoSymbol (joinRInfo symbol typ) = symbol := by
  apply (UInt32.toNat_inj).mp
  simp [rInfoSymbol, joinRInfo, UInt32.ofNat, UInt64.ofNat]
  simp only [UInt32.toNat_ofNat, UInt64.toNat_ofNat]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [h32, h64]
  change ((symbol.toNat * 4294967296 + typ.toNat) % 18446744073709551616) / 4294967296 % 4294967296 = symbol.toNat
  have hs : symbol.toNat < 2 ^ 32 := u32Bound symbol
  have ht : typ.toNat < 2 ^ 32 := u32Bound typ
  have hsum : symbol.toNat * 4294967296 + typ.toNat < 18446744073709551616 := by omega
  rw [Nat.mod_eq_of_lt hsum]
  omega

theorem rInfoType_join (symbol typ : UInt32) :
    rInfoType (joinRInfo symbol typ) = typ := by
  apply (UInt32.toNat_inj).mp
  simp [rInfoType, joinRInfo, UInt32.ofNat, UInt64.ofNat]
  simp only [UInt32.toNat_ofNat, UInt64.toNat_ofNat]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [h32, h64]
  change ((symbol.toNat * 4294967296 + typ.toNat) % 18446744073709551616) % 4294967296 % 4294967296 = typ.toNat
  have hs : symbol.toNat < 2 ^ 32 := u32Bound symbol
  have ht : typ.toNat < 2 ^ 32 := u32Bound typ
  have hsum : symbol.toNat * 4294967296 + typ.toNat < 18446744073709551616 := by omega
  rw [Nat.mod_eq_of_lt hsum]
  omega

theorem joinRInfo_split (value : UInt64) :
    joinRInfo (rInfoSymbol value) (rInfoType value) = value := by
  apply (UInt64.toNat_inj).mp
  simp [joinRInfo, rInfoSymbol, rInfoType, UInt32.ofNat, UInt64.ofNat]
  simp only [UInt32.toNat_ofNat, UInt64.toNat_ofNat]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [h32, h64]
  change (value.toNat / 4294967296 % 4294967296 * 4294967296 + value.toNat % 4294967296 % 4294967296) % 18446744073709551616 = value.toNat
  have hv : value.toNat < 18446744073709551616 := by
    have h := u64Bound value
    simpa [h64] using h
  rw [Nat.mod_mod]
  have hdecomp := Nat.mod_add_div value.toNat 4294967296
  omega

end Silmaril.Proofs.Elf.CAbi.Records
