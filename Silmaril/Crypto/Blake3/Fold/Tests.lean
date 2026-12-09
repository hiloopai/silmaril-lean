module

import Silmaril.Crypto.Blake3.Fold.Thms

/-! Kernel-checked examples for the BLAKE3 fold views. The digests are the official BLAKE3 test
vectors (input byte `i` is `i % 251`), checked by `decide +kernel` against the scalar
specification `compress32`. -/

namespace Silmaril.Crypto.Blake3.Fold.Tests

open Silmaril Silmaril.Crypto.Blake3

def input (n : Nat) : Bytes := (List.range n).map fun i => UInt8.ofNat (i % 251)

/-! ## Shapes: non-power-of-two chunk counts put the largest power of two on the left -/

example : (chunkTree 1024 0 (input 1024)).map Chunk.index = .leaf 0 := by decide +kernel

example : (chunkTree 1024 0 (input 2049)).map Chunk.index =
    .node (.node (.leaf 0) (.leaf 1)) (.leaf 2) := by decide +kernel

example : (chunkTree 1024 0 (input 5121)).map Chunk.index =
    .node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3)))
      (.node (.leaf 4) (.leaf 5)) := by decide +kernel

/-- Chunk indices continue from `first` (a right subtree starts at its first chunk). -/
example : (chunkTree 1024 7 (input 3000)).map Chunk.index =
    .node (.node (.leaf 7) (.leaf 8)) (.leaf 9) := by decide +kernel

/-- Chunk sizes: full chunks, then a short last chunk. -/
example : (chunkTree 1024 0 (input 2049)).map (·.bytes.length) =
    .node (.node (.leaf 1024) (.leaf 1024)) (.leaf 1) := by decide +kernel

/-- Node metadata of the annotated view: first chunk, chunk count, byte count. -/
example : (chunkATree 1024 0 (input 2049)).mapLeaves (fun _ => ()) =
    .node ⟨0, 3, 2049⟩ (.node ⟨0, 2, 2048⟩ (.leaf ()) (.leaf ())) (.leaf ()) := by decide +kernel

/-- The empty input is one empty chunk. -/
example : chunkTree 1024 0 [] = .leaf ⟨0, []⟩ := by decide +kernel

/-! ## Digests (official test vectors) -/

/-- Empty input: a single ROOT chunk compression. -/
example : hashFold compress32 (input 0) =
    [0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6, 0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
     0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7, 0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62] := by
  decide +kernel

/-- Three chunks (non-power-of-two, one-byte last chunk): a ROOT parent over a two-chunk subtree
and a one-chunk subtree. -/
example : hashFold compress32 (input 2049) =
    [0x5f, 0x4d, 0x72, 0xf4, 0x0d, 0x7a, 0x5f, 0x82, 0xb1, 0x5c, 0xa2, 0xb2, 0xe4, 0x4b, 0x1d, 0xe3,
     0xc2, 0xef, 0x86, 0xc4, 0x26, 0xc9, 0x5c, 0x1a, 0xf0, 0xb6, 0x87, 0x95, 0x22, 0x56, 0x30, 0x30] := by
  decide +kernel

/-- The existing executable `hash?` agrees, by `hash_compress32` rather than evaluation. -/
example : hash? (some ∘ compress32) (input 0) = some (hashFold compress32 (input 0)) :=
  hash_compress32 _ (by decide)

end Silmaril.Crypto.Blake3.Fold.Tests
