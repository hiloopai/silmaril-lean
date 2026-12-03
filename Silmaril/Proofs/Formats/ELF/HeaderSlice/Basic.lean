module

public import Silmaril.Formats.ELF.HeaderSlice.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.ELF.HeaderSlice

open Silmaril.Formats.ELF.HeaderSlice

theorem readLE_lt {byteAt : Nat → Option (BitVec 8)} {offset width value : Nat}
    (h : readLE byteAt offset width = some value) : value < 256 ^ width := by
  induction width generalizing offset value with
  | zero =>
    cases Option.some.inj h
    decide
  | succ width ih =>
    cases first : byteAt offset with
    | none => simp [readLE, first] at h
    | some byte =>
      cases rest : readLE byteAt (offset + 1) width with
      | none => simp [readLE, first, rest] at h
      | some tail =>
        have eq : byte.toNat + 256 * tail = value := by simpa [readLE, first, rest] using h
        have byteLt : byte.toNat < 256 := byte.isLt
        have tailLt := ih rest
        rw [← eq, Nat.pow_succ, Nat.mul_comm (256 ^ width)]
        omega

theorem decode_congr {left right : SliceReader} (agree : Agree left right) (fileSize : Nat) :
    decode left fileSize = decode right fileSize := by
  have reads : (fun field : Field => field.read left) = (fun field => field.read right) :=
    funext agree
  unfold decode decodeFields
  rw [reads]

end Silmaril.Proofs.Formats.ELF.HeaderSlice
