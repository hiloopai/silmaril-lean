module

import Silmaril.Machine.PageStorage.Thms
import Silmaril.Machine.PageStorage.Lanes.Thms
import Silmaril.Prelude.Sector.ChunkPage.Thms

/-! # Storage page representations: kernel-checked examples

The same 4096 bytes as a `Machine.Page.Page 12`, a `LanePage` and a `ChunkPage`: byte access,
update, chunk extraction and conversion agree. -/

set_option exponentiation.threshold 8192

namespace Silmaril.Machine.PageStorage

open Silmaril.Machine.Page StoragePage

/-- Byte `i` is `(i + i / 1024) % 256`: the four chunks differ. -/
private def data : List UInt8 := (List.range 4096).map fun i => UInt8.ofNat (i + i / 1024)

private def tree : Page 12 := StoragePage.ofListLE data
private def lanes : LanePage := StoragePage.ofListLE data

-- Byte access and the lane byte order: lane 1 holds bytes 32 … 63, byte 0 of a lane is its low
-- byte.
example : getByte tree 1024 = 1 ∧ getByte lanes 1024 = 1 ∧ getByte lanes 4095 = 2 ∧
    (LaneTree.lanes lanes)[1]!.toNat % 256 = 32 := by
  decide +kernel

-- Update.
example : getByte (setByte tree 3000 0xAB) 3000 = 0xAB ∧
    getByte (setByte lanes 3000 0xAB) 3000 = 0xAB ∧
    getByte (setByte lanes 3000 0xAB) 3001 = getByte lanes 3001 := by
  decide +kernel

-- Chunk extraction agrees across representations.
example : StoragePage.chunk tree 2 = StoragePage.chunk lanes 2 ∧
    StoragePage.chunk lanes 3 = ChunkPage.chunk (StoragePage.ofListLE data) 3 := by
  decide +kernel

-- Sector lookup through the `ChunkPage` conversion is the corresponding 4 KiB byte lookup.
example : ((StoragePage.convert ChunkPage tree).sector ⟨3, by decide⟩).getByte ⟨17, by decide⟩ =
    tree.readFin ⟨512 * 3 + 17, by decide⟩ := by
  decide +kernel

-- A constant page is one `uniform` node; conversion keeps the bytes.
example : (StoragePage.ofListLE (List.replicate 4096 7) : Page 12).nodeCount = 1 ∧
    getByte (convert (Page 12) lanes) 2048 = 2 ∧
    StoragePage.chunk (convert ChunkPage lanes) 1 = StoragePage.chunk lanes 1 := by
  decide +kernel

end Silmaril.Machine.PageStorage
