module

import Silmaril.Prelude.Sector.ChunkPage.Thms

/-! # Storage pages as four chunks: kernel-checked examples -/

set_option exponentiation.threshold 8192

namespace Silmaril.ChunkPage

open StoragePage

/-- Byte `i` is `(i + i / 1024) % 256`: the four chunks differ. -/
private def data : List UInt8 := (List.range 4096).map fun i => UInt8.ofNat (i + i / 1024)

private def page : ChunkPage := ofListLE data

-- Byte access agrees with the list; chunk `q` starts with byte `q`.
example : page.getByte 0 = 0 ∧ page.getByte 1024 = 1 ∧ page.getByte 4095 = 2 ∧
    (page.chunk 2).getByte 0 = 2 ∧ (page.chunk 3).getByte 1023 = 2 := by
  decide +kernel

-- Round trip, update, and the derived constructors.
example : page.toListLE = data ∧ (page.setByte 2048 0xAB).getByte 2048 = 0xAB ∧
    (page.setByte 2048 0xAB).getByte 2047 = page.getByte 2047 ∧
    (ofChunks (fun q => page.chunk q) : ChunkPage) = page ∧
    (ofList? (List.replicate 4095 0) : Option ChunkPage) = none := by
  decide +kernel

end Silmaril.ChunkPage
