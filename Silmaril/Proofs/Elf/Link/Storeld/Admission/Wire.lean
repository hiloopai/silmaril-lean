module

public import Silmaril.Elf.Link.Storeld.Admission.Wire.Defs
public import Silmaril.Formats.Mtc.Thms

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Admission.Wire

open Silmaril.Formats
open Silmaril.Elf.Link
open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Admission.Wire

theorem putLE_length (width value : Nat) : (Mtc.putLE width value).length = width := by
  induction width generalizing value <;> simp_all [Mtc.putLE]

theorem leNat_putLE (width value : Nat) : Mtc.leNat (Mtc.putLE width value) = value % 256 ^ width := by
  induction width generalizing value with
  | zero => simp [Mtc.putLE, Mtc.leNat, Nat.mod_one]
  | succ width ih =>
    simp only [Mtc.putLE, Mtc.leNat, ih]
    simp
    rw [Nat.pow_succ', Nat.mod_mul]

theorem putU64_length (value : Nat) : (Mtc.putU64 value).length = 8 := by
  simp [Mtc.putU64, putLE_length]

theorem getU64_putU64 {value : Nat} (fits : value < 2 ^ 64) : getU64 (Mtc.putU64 value) = value := by
  simp only [getU64, Mtc.putU64, List.reverse_reverse, leNat_putLE]
  exact Nat.mod_eq_of_lt (by simpa using fits)

theorem ofBytes_toList (d : Mtc.Digest) : Mtc.Digest.ofBytes d.toList = d := by
  apply Vector.ext
  intro i hi
  simp [Mtc.Digest.ofBytes]

theorem putRoot_length (root : Storeld.Digest) : (putRoot root).length = 32 := by
  simp [putRoot]

theorem getRoot_putRoot (root : Storeld.Digest) : getRoot (putRoot root) = root := by
  simp [getRoot, putRoot, ofBytes_toList, Mtc.Digest.toBitVecLE_ofBitVecLE]

theorem field_eq (pre mid post : Mtc.Bytes) :
    field (pre ++ (mid ++ post)) pre.length mid.length = mid := by
  simp [field]

end Silmaril.Proofs.Elf.Link.Storeld.Admission.Wire
