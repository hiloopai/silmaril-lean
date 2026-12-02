module

import Silmaril.Machine.PageStorage.Thms
import Silmaril.Crypto.Blake3.Page.ChunkPage.Thms

/-! Kernel-checked examples: `Machine.Page.Page 12` pages are hashed through their bytes.

`Page 12` has no `ByteView` (two different trees can hold the same bytes), so it enters paged
BLAKE3 through `StoragePage.convert ChunkPage`, which depends only on the byte view
(`ChunkPage.convert_eq_of_equiv`). -/

set_option exponentiation.threshold 8192

namespace Silmaril.Machine.PageStorage.Paged.Tests

open Silmaril Silmaril.Machine.Page Silmaril.Crypto.Blake3

/-- 4096 zero bytes as one `uniform` node. -/
def flat : Page 12 := .uniform 0

/-- The same bytes as an uncollapsed branch (built without `mkBranch`). -/
def split : Page 12 := .branch (.uniform 0) (.uniform 0)

-- Different trees, same bytes, same `ChunkPage`.
example : flat.nodeCount = 1 ∧ split.nodeCount = 3 ∧
    StoragePage.convert ChunkPage flat = StoragePage.convert ChunkPage split := by
  decide +kernel

-- The one-byte message `[0]` held in a zero page hashes to the official BLAKE3 vector for the
-- one-byte input.
example : (PagedBytes.ofBytes ((ByteView.bytes (StoragePage.convert ChunkPage flat)).take 1) :
      PagedBytes ChunkPage).blake3HashSwar =
    [0x2d, 0x3a, 0xde, 0xdf, 0xf1, 0x1b, 0x61, 0xf1, 0x4c, 0x88, 0x6e, 0x35, 0xaf, 0xa0, 0x36, 0x73,
     0x6d, 0xcd, 0x87, 0xa7, 0x4d, 0x27, 0xb5, 0xc1, 0x51, 0x02, 0x25, 0xd0, 0xf5, 0x92, 0xe2,
     0x13] := by
  decide +kernel

end Silmaril.Machine.PageStorage.Paged.Tests
