module

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.Fnv32

/-- FNV-1a over raw octets, with multiplication reduced by the `UInt32`
carrier. No seed, text decoding or table-slot normalization is involved. -/
def word (bytes : ByteArray) : UInt32 :=
  bytes.data.foldl (fun word byte => (word ^^^ byte.toUInt32) * 16777619) 2166136261

/-- Natural-number specification: XOR the octet before multiplying and reduce
modulo 2^32 after each step. -/
def residue (bytes : List UInt8) : Nat :=
  bytes.foldl (fun word byte => ((word ^^^ byte.toNat) * 16777619) % 4294967296) 2166136261

end Silmaril.Languages.Starlark.Lists.Fnv32
