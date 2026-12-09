module

public import Silmaril.Languages.Starlark.Lists.Fnv32.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.Fnv32

open Silmaril.Languages.Starlark.Lists.Fnv32

private theorem fold_toNat (bytes : List UInt8) (seed : UInt32) :
    (bytes.foldl (fun (word : UInt32) byte => (word ^^^ byte.toUInt32) * 16777619) seed).toNat =
      bytes.foldl (fun word byte => ((word ^^^ byte.toNat) * 16777619) % 4294967296) seed.toNat := by
  induction bytes generalizing seed with
  | nil => rfl
  | cons byte rest ih =>
    simp only [List.foldl_cons, ih, UInt32.toNat_mul, UInt32.toNat_xor, UInt8.toNat_toUInt32]
    rfl

theorem word_toNat (bytes : ByteArray) : (word bytes).toNat = residue bytes.data.toList := by
  rw [word, ← Array.foldl_toList, fold_toNat]
  rfl

end Silmaril.Proofs.Languages.Starlark.Lists.Fnv32
