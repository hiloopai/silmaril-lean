module

public import Silmaril.Machine.HDD.Thms
public import Generated.LeanHdd.SqliteS4096.Tile_01_00000008
public import Generated.LeanHdd.SqliteS4096.Tile_01_00000009

@[expose] public section

namespace Generated.LeanHdd.SqliteS4096.Tile_02_00000002

open Silmaril Silmaril.Machine.HDD

def tree : Tree 12 7 :=
  (.branch
    (.branch
      Generated.LeanHdd.SqliteS4096.Tile_01_00000008.tree
      Generated.LeanHdd.SqliteS4096.Tile_01_00000009.tree
    )
    .zero
  )

theorem route_Tile_01_00000008 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 131072) :
    tree.readRange (0 + off) count = Generated.LeanHdd.SqliteS4096.Tile_01_00000008.tree.readRange off count := by
  unfold tree
  rw [Tree.readRange_branch_left _ _ (off := 0 + off) _hn
    (by change 0 + off + count ≤ 262144; omega)]
  rw [Tree.readRange_branch_left _ _ (off := 0 + off) _hn
    (by change 0 + off + count ≤ 131072; omega)]
  all_goals simp only [Nat.zero_add]
  all_goals rfl

theorem route_Tile_01_00000009 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 131072) :
    tree.readRange (131072 + off) count = Generated.LeanHdd.SqliteS4096.Tile_01_00000009.tree.readRange off count := by
  unfold tree
  rw [Tree.readRange_branch_left _ _ (off := 131072 + off) _hn
    (by change 131072 + off + count ≤ 262144; omega)]
  rw [Tree.readRange_branch_right _ _ (off := 131072 + off) _hn
    (by change 131072 ≤ 131072 + off; omega),
    show capacity 12 5 = 131072 by decide,
    show 131072 + off - 131072 = 0 + off by omega]
  all_goals simp only [Nat.zero_add]
  all_goals rfl

theorem zero_00000320_06 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 262144) :
    tree.readRange (262144 + off) count = KBytes.zeros count := by
  unfold tree
  rw [Tree.readRange_branch_right _ _ (off := 262144 + off) _hn
    (by change 262144 ≤ 262144 + off; omega),
    show capacity 12 6 = 262144 by decide,
    show 262144 + off - 262144 = 0 + off by omega]
  all_goals simp only [Nat.zero_add]
  rw [Tree.readRange_zero, Nat.min_eq_left]
  change count ≤ 262144 - off
  omega

end Generated.LeanHdd.SqliteS4096.Tile_02_00000002
