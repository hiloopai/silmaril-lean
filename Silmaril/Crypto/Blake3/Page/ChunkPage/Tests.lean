module

import Silmaril.Crypto.Blake3.Page.ChunkPage.Thms

/-! Kernel-checked examples: BLAKE3 over byte strings stored as 4 KiB `ChunkPage`s (four 1024-byte
chunks per page). The digests are the official BLAKE3 test vectors (input byte `i` is `i % 251`),
the same ones `Silmaril.Crypto.Blake3.Page.Paged.Tests` checks for 1024-byte pages. -/

set_option exponentiation.threshold 8192

namespace Silmaril.Crypto.Blake3.Page.ChunkPage.Tests

open Silmaril Silmaril.Crypto.Blake3

def input (n : Nat) : Bytes := (List.range n).map fun i => UInt8.ofNat (i % 251)

/-! ## Representation: page counts and hashed chunks -/

-- The empty string has no pages and hashes no chunk bytes.
example : (PagedBytes.empty : PagedBytes ChunkPage).pageList.length = 0 ∧
    (PagedBytes.empty : PagedBytes ChunkPage).blake3Input.pages.length = 0 := by
  decide +kernel

-- Short tail: one byte is one page; its three padding-only chunks are not hashed.
example : (PagedBytes.ofBytes (input 1) : PagedBytes ChunkPage).pageList.length = 1 ∧
    (PagedBytes.ofBytes (input 1) : PagedBytes ChunkPage).blake3Input.pages.length = 1 := by
  decide +kernel

-- Multi-page: 4097 bytes are two pages; five chunks hold message bytes (the last one 1 byte).
example : (PagedBytes.ofBytes (input 4097) : PagedBytes ChunkPage).pageList.length = 2 ∧
    (PagedBytes.ofBytes (input 4097) : PagedBytes ChunkPage).blake3Input.pages.length = 5 ∧
    (PagedBytes.ofBytes (input 4097) : PagedBytes ChunkPage).size = 4097 := by
  decide +kernel

/-! ## Digests (official test vectors) -/

-- Empty input.
example : (PagedBytes.ofBytes (input 0) : PagedBytes ChunkPage).blake3HashSwar =
    [0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6, 0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
     0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7, 0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32,
     0x62] := by
  decide +kernel

-- Short tail inside the first chunk of one page.
example : (PagedBytes.ofBytes (input 1) : PagedBytes ChunkPage).blake3HashSwar =
    [0x2d, 0x3a, 0xde, 0xdf, 0xf1, 0x1b, 0x61, 0xf1, 0x4c, 0x88, 0x6e, 0x35, 0xaf, 0xa0, 0x36, 0x73,
     0x6d, 0xcd, 0x87, 0xa7, 0x4d, 0x27, 0xb5, 0xc1, 0x51, 0x02, 0x25, 0xd0, 0xf5, 0x92, 0xe2,
     0x13] := by
  decide +kernel

-- Short tail in chunk 3 of one page.
example : (PagedBytes.ofBytes (input 3073) : PagedBytes ChunkPage).blake3HashSwar =
    [0x71, 0x24, 0xb4, 0x95, 0x01, 0x01, 0x2f, 0x81, 0xcc, 0x7f, 0x11, 0xca, 0x06, 0x9e, 0xc9, 0x22,
     0x6c, 0xec, 0xb8, 0xa2, 0xc8, 0x50, 0xcf, 0xe6, 0x44, 0xe3, 0x27, 0xd2, 0x2d, 0x3e, 0x1c,
     0xd3] := by
  decide +kernel

-- Two pages: a full page, then a one-byte tail.
example : (PagedBytes.ofBytes (input 4097) : PagedBytes ChunkPage).blake3HashSwar =
    [0x9b, 0x40, 0x52, 0xb3, 0x8f, 0x1c, 0x5f, 0xc8, 0xb1, 0xf9, 0xff, 0x7a, 0xc7, 0xb2, 0x7c, 0xd2,
     0x42, 0x48, 0x7b, 0x3d, 0x89, 0x0d, 0x15, 0xc9, 0x6a, 0x1c, 0x25, 0xb8, 0xaa, 0x0f, 0xb9,
     0x95] := by
  decide +kernel

end Silmaril.Crypto.Blake3.Page.ChunkPage.Tests
