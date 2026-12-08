module

public import Silmaril.Formats.Dasl.Star.Defs

/-! STAR's magic bytes never start a CAR file: read as a CAR, `2A` is a header length of 42 and
`6C` would be the first byte of the header, a CBOR text-string head, while a CAR header is a
map. -/

public section

namespace Silmaril.Proofs.Formats.Dasl.Star

open Silmaril.Formats.Cbor
open Silmaril.Formats.Dasl.Star

private theorem ofNat_ne {n : Nat} (lt : n < 256) (ne : n ≠ 0x6C) : UInt8.ofNat n ≠ 0x6C := by
  intro same
  have := congrArg UInt8.toNat same
  simp at this
  omega

theorem mapEncode_ne (entries : List (Value × Value)) (tail : Bytes) :
    (Value.map entries).encode ≠ 0x6C :: tail := by
  simp only [Value.encode, encodeHead]
  split
  · rename_i small
    intro same
    exact ofNat_ne (by omega) (by omega) (List.cons.inj (List.cons_append .. ▸ same)).1
  · split <;> (try split) <;> (try split) <;>
      (simp only [List.cons_append, ne_eq, List.cons.injEq, not_and]
       intro same
       exact absurd same (ofNat_ne (by omega) (by omega)))

theorem header_parse?_text {Link : Type} (format : Silmaril.Formats.Car.Format Link)
    (tail : Bytes) : Silmaril.Formats.Car.Header.parse? format (0x6C :: tail) = none := by
  unfold Silmaril.Formats.Car.Header.parse?
  cases decoded : decode (0x6C :: tail) with
  | none => rfl
  | some value =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i checks
      cases value with
      | map entries => exact absurd checks.1 (mapEncode_ne entries tail)
      | _ => rfl
    · rfl

theorem car_parse?_magic {Link : Type} (format : Silmaril.Formats.Car.Format Link)
    (rest : Bytes) : Silmaril.Formats.Car.parse? format (magic ++ rest) = none := by
  have read : Silmaril.Formats.Car.readLength? (magic ++ rest) =
      some (42, 0x6C :: 0x01 :: 0x00 :: rest) := by
    simp [magic, Silmaril.Formats.Car.readLength?, Silmaril.Formats.Car.varintBytes,
      Silmaril.Formats.Car.readVarint]
  unfold Silmaril.Formats.Car.parse?
  rw [read]
  simp [List.take_succ_cons, header_parse?_text]

end Silmaril.Proofs.Formats.Dasl.Star

end
