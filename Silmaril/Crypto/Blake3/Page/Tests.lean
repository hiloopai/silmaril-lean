module

import Silmaril.Crypto.Blake3.Page.Thms

/-! Kernel-checked examples for paged BLAKE3. The digests are the official BLAKE3 test vectors
(input byte `i` is `i % 251`), checked by `decide +kernel` with the scalar specification
`compress32`. Pages are built from lists here (`KBytes.leVal` of 1024 bytes). The kernel cost is
dominated by `compress32` (about half a second per compression; see
`benchmarks/blake3-page/README.md`), so these examples use at most one page. The official vectors
up to 16 KiB are checked with the SWAR backend in `Silmaril.Crypto.Blake3.Page.Swar.Tests`. -/

namespace Silmaril.Crypto.Blake3.Page.Tests

open Silmaril Silmaril.Crypto.Blake3

def input (n : Nat) : Bytes := (List.range n).map fun i => UInt8.ofNat (i % 251)

/-- Page `k` of the test input: stream bytes `1024 k … 1024 k + 1023`. -/
def page (k : Nat) : Blake3Page :=
  Blake3Page.ofNatWrap (KBytes.leVal ((List.range 1024).map fun i => UInt8.ofNat ((1024 * k + i) % 251)))

/-! ## Shapes and metadata (no compression) -/

/-- Five pages and a one-byte tail: six chunks, the largest power of two (4) on the left, and the
tail as a chunk of logical length 1. -/
example : (PagedInput.ofPagesTail 0 [page 0, page 1, page 2, page 3, page 4] [0]).tree.map
      (fun c => (c.index, c.len)) =
    .node (.node (.node (.leaf (0, 1024)) (.leaf (1, 1024))) (.node (.leaf (2, 1024)) (.leaf (3, 1024))))
      (.node (.leaf (4, 1024)) (.leaf (5, 1))) := by decide +kernel

/-- Node metadata: first chunk, chunk count and byte count. Chunk indices start at `first`. -/
example : (PagedInput.ofPagesTail 7 [page 0, page 1] [0]).aTree.mapLeaves (fun _ => ()) =
    .node ⟨7, 3, 2049⟩ (.node ⟨7, 2, 2048⟩ (.leaf ()) (.leaf ())) (.leaf ()) := by decide +kernel

/-- The empty input has no pages and one empty chunk. -/
example : (⟨0, [], 0⟩ : PagedInput).tree = .leaf ⟨0, Blake3Page.zero, 0⟩ := by decide +kernel

/-- An explicit tail is not padded into the message; read as a whole page, it would be. -/
example : (PagedInput.ofPagesTail 0 [] [0x2a]).bytes = [0x2a] := by decide +kernel
example : (PagedInput.ofPages 0 [PagedInput.tailPage [0x2a]]).bytes.length = 1024 := by decide +kernel

/-- Validity is checked: missing or unused pages are rejected. -/
example : ¬ (⟨0, [page 0], 1025⟩ : PagedInput).Valid := by decide
example : ¬ (⟨0, [page 0, page 1], 1024⟩ : PagedInput).Valid := by decide

/-! ## Digests (official test vectors) -/

/-- Empty input: one ROOT compression of an empty chunk. -/
example : (⟨0, [], 0⟩ : PagedInput).hash compress32 =
    [0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6, 0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
     0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7, 0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62] := by
  decide +kernel

/-- One byte, as an explicit short tail with no full pages: a single partial ROOT chunk. -/
example : (PagedInput.ofPagesTail 0 [] [0]).hash compress32 =
    [0x2d, 0x3a, 0xde, 0xdf, 0xf1, 0x1b, 0x61, 0xf1, 0x4c, 0x88, 0x6e, 0x35, 0xaf, 0xa0, 0x36, 0x73,
     0x6d, 0xcd, 0x87, 0xa7, 0x4d, 0x27, 0xb5, 0xc1, 0x51, 0x02, 0x25, 0xd0, 0xf5, 0x92, 0xe2, 0x13] := by
  decide +kernel

/-- Exactly one page: the singleton digest is the page's ROOT output (counter 0, flags on the last
block `CHUNK_END | ROOT`), read from the two sectors. -/
example : (PagedInput.ofPages 0 [page 0]).hash compress32 =
    [0x42, 0x21, 0x47, 0x39, 0xf0, 0x95, 0xa4, 0x06, 0xf3, 0xfc, 0x83, 0xde, 0xb8, 0x89, 0x74, 0x4a,
     0xc0, 0x0d, 0xf8, 0x31, 0xc1, 0x0d, 0xaa, 0x55, 0x18, 0x9b, 0x5d, 0x12, 0x1c, 0x85, 0x5a, 0xf7] := by
  decide +kernel

/-! ## By theorem rather than evaluation -/

/-- The executable `hash?` on the materialized bytes agrees with the paged digest. -/
example : hash? (some ∘ compress32) (PagedInput.ofPages 0 [page 0, page 1, page 2]).bytes =
    some ((PagedInput.ofPages 0 [page 0, page 1, page 2]).hash compress32) :=
  PagedInput.hash?_eq compress32 (PagedInput.valid_ofPages 0 _) rfl (by decide)

/-- A page's CV from its sectors is the spec CV of its bytes, for any compression function. -/
example (compress : Input → CV) (chunk : Nat) :
    pageCV compress chunk (page 0) = chunkCV compress ⟨chunk, (page 0).toListLE⟩ :=
  pageCV_eq compress chunk (page 0)

end Silmaril.Crypto.Blake3.Page.Tests
