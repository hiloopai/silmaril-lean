module

public import HddSqlite.S4096.FirstLeaf
public import HddSqlite.S4096.SecondLeaf
public import HddSqlite.S4096.Full

public section

namespace HddSqlite.S4096

open Silmaril.Machine.HDD
open Generated.LeanHdd.SqliteS4096

/-- A nonempty window in the first leaf can use its local read and range theorems. -/
theorem firstLeaf_range (off count : Nat) (nonempty : count ≠ 0)
    (fits : off + count ≤ 32768) :
    file.readRange off count = Leaf_00000000.tree.readRange off count := by
  rw [readRange_inFile nonempty (Nat.le_trans fits (by decide))]
  calc
    tree.readRange off count = Tile_02_00000000.tree.readRange off count := by
      simpa only [Nat.zero_add] using
        route_Tile_02_00000000 off count nonempty (Nat.le_trans fits (by decide))
    _ = Tile_01_00000000.tree.readRange off count := by
      simpa only [Nat.zero_add] using
        Tile_02_00000000.route_Tile_01_00000000 off count nonempty (Nat.le_trans fits (by decide))
    _ = _ := by
      simpa only [Nat.zero_add] using Tile_01_00000000.route_Leaf_00000000 off count nonempty fits

/-- The corresponding bound routes windows in the second leaf. -/
theorem secondLeaf_range (off count : Nat) (nonempty : count ≠ 0)
    (fits : off + count ≤ 32768) :
    file.readRange (32768 + off) count = Leaf_00000001.tree.readRange off count := by
  have span : 32768 + off + count ≤ 65536 := by omega
  rw [readRange_inFile nonempty (Nat.le_trans span (by decide))]
  calc
    tree.readRange (32768 + off) count = Tile_02_00000000.tree.readRange (32768 + off) count := by
      simpa only [Nat.zero_add] using
        route_Tile_02_00000000 (32768 + off) count nonempty (Nat.le_trans span (by decide))
    _ = Tile_01_00000000.tree.readRange (32768 + off) count := by
      simpa only [Nat.zero_add] using
        Tile_02_00000000.route_Tile_01_00000000 (32768 + off) count nonempty
          (Nat.le_trans span (by decide))
    _ = _ := Tile_01_00000000.route_Leaf_00000001 off count nonempty fits

/-- The first complete logical page names the first packed sector. -/
theorem firstPage : file.readPage 0 = Leaf_00000000.sector_00000000 := by
  rw [File.readPage_eq_root file (i := 0) (by decide)]
  decide +kernel

/-- An eight-byte window crossing the first generated module boundary. -/
theorem crossLeaf : Full.read 32765 8 = some 0x10def8000000 := by decide +kernel

/-- Padded reads supply exactly the requested zeros at logical EOF. -/
theorem paddedAtEof :
    (file.readPadded fileLength 8).len = 8 ∧
    (file.readPadded fileLength 8).read 0 8 = 0 := by decide +kernel

end HddSqlite.S4096
