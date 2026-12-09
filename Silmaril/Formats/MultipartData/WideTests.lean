module

import Silmaril.Formats.MultipartData.Wide

/-! # Checking the wide fixtures from an importing module

Selected-value checks unfold only the selected constant. Path facts use the emitted
`get?_path` theorems, which were checked when `Wide` was built. The `events` checks
deliberately traverse whole roots in the kernel to pin exact values and order.
-/

namespace Silmaril.Formats.MultipartData.WideTests

open Wide

private def num (i : Nat) : Value := .scalar (some (.number ⟨false, i, 0⟩))

-- Selected values on both sides of the 16-element leaf groups and the 256-element branches.
example : wideArray_0 = num 0 := rfl
example : wideArray_15 = num 15 := rfl
example : wideArray_16 = num 16 := rfl
example : wideArray_255 = num 255 := rfl
example : wideArray_256 = num 256 := rfl
example : wideArray_1023 = num 1023 := rfl
example : wideArray_1023.path = [.index 1023] := rfl
example : wideArray.get? wideArray_1023.path = some (num 1023) := wideArray_1023.get?_path
example : wideArray.get? wideArray_0.path = some (num 0) := wideArray_0.get?_path

example : wideObject_k0 = num 0 := rfl
example : wideObject_k16 = num 16 := rfl
example : wideObject_k1023 = num 1023 := rfl
example : wideObject_k1023.path = [.key [107, 49, 48, 50, 51]] := rfl
example : wideObject.get? wideObject_k1023.path = some (num 1023) := wideObject_k1023.get?_path

/-- Events with decidable equality: a tag, a scalar, and key units. -/
private abbrev Code := Nat × Json.Scalar Json.Decimal × Json.Units

private def code : Json.Event → Code
  | .scalar s => (0, s, [])
  | .key k => (1, none, k)
  | .startArray => (2, none, [])
  | .endArray => (3, none, [])
  | .startObject => (4, none, [])
  | .endObject => (5, none, [])

private def scalar (s : Json.Scalar Json.Decimal) : Code := (0, s, [])
private def key (k : Json.Units) : Code := (1, none, k)
private def ascii (codes : List Nat) : Json.Units := codes.map Nat.toUInt16
/-- Decimal digits of `i < 10000`, by structural recursion so the kernel can evaluate it. -/
private def digits (i : Nat) : Json.Units := go 4 i []
where
  go : Nat → Nat → Json.Units → Json.Units
    | 0, _, acc => acc
    | fuel + 1, n, acc =>
      let acc := (48 + n % 10).toUInt16 :: acc
      if n < 10 then acc else go fuel (n / 10) acc
private def number (i : Nat) : Code := scalar (some (.number ⟨false, i, 0⟩))
private def string (units : Json.Units) : Code := scalar (some (.string units))

example : (Json.events wideArray).map code =
    (2, none, []) :: (List.range 1024).map number ++ [(3, none, [])] := by
  decide +kernel

example : (Json.events wideObject).map code =
    (4, none, []) :: (List.range 1024).flatMap (fun i => [key (107 :: digits i), number i]) ++
      [(5, none, [])] := by
  decide +kernel

private def rowName (i : Nat) : Json.Units :=
  ascii [114, 111, 119, 32] ++ digits i ++ ascii (32 :: List.replicate 40 120)

private def row (i : Nat) : List Code :=
  [(4, none, []), key (ascii [105, 100]), number i, key (ascii [110, 97, 109, 101]),
    string (rowName i), key (ascii [116, 97, 103, 115]), (2, none, []),
    scalar (some (.bool true)), scalar (some (.bool false)), scalar none, (3, none, []),
    (5, none, [])]

private def longKey : Json.Units :=
  ascii ((List.range 26).map (97 + ·) ++ (List.range 10).map (65 + ·))

private def text : Json.Units := [0xd83d, 0xde00] ++ ascii (List.replicate 80 120) ++ [0xd800]

example : (Json.events mixed).map code =
    [(4, none, []), key (ascii [114, 111, 119, 115]), (2, none, [])] ++
      (List.range 48).flatMap row ++
      [(3, none, []), key longKey, (4, none, []), key (ascii [100, 101, 101, 112])] ++
      List.replicate 40 (2, none, []) ++
      [scalar (some (.number ⟨false, 15, -4⟩)), string (ascii [101, 110, 100])] ++
      List.replicate 40 (3, none, []) ++
      [(5, none, []), key (ascii [116, 101, 120, 116]), string text, (5, none, [])] := by
  decide +kernel

example : (Json.events mixed_rows_47).map code = row 47 := by decide +kernel
example : mixed_rows_47_name.path = [.key (ascii [114, 111, 119, 115]), .index 47,
    .key (ascii [110, 97, 109, 101])] := by decide +kernel
example : mixed.get? mixed_rows_47_name.path = some mixed_rows_47_name :=
  mixed_rows_47_name.get?_path
example : (Json.events mixed_rows_47_name).map code = [string (rowName 47)] := by decide +kernel
example : mixed_rows_16_tags_2 = .scalar none := rfl
example : mixed_abcdefghijklmnopqrstuvwxyzABCDEFGHIJ_deep_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_1 =
    .scalar (some (.string [101, 110, 100])) := rfl
example : mixed_abcdefghijklmnopqrstuvwxyzABCDEFGHIJ_deep_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_1.path.length =
    42 := by decide +kernel
example : mixed.get? mixed_abcdefghijklmnopqrstuvwxyzABCDEFGHIJ_deep_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_1.path =
    some (.scalar (some (.string [101, 110, 100]))) :=
  mixed_abcdefghijklmnopqrstuvwxyzABCDEFGHIJ_deep_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_0_1.get?_path
example : (Json.events mixed_text).map code = [string text] := by decide +kernel
example : mixed.get? mixed_text.path = some mixed_text := mixed_text.get?_path

end Silmaril.Formats.MultipartData.WideTests
