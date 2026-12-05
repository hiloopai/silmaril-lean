module

public import Silmaril.Machine.HDD.Thms
public import Generated.LeanHdd.SqliteS1024.Tile_01_00000004
public import Generated.LeanHdd.SqliteS1024.Tile_01_00000005
public import Generated.LeanHdd.SqliteS1024.Tile_01_00000006
public import Generated.LeanHdd.SqliteS1024.Tile_01_00000007

@[expose] public section

namespace Generated.LeanHdd.SqliteS1024.Tile_02_00000001

open Silmaril Silmaril.Machine.HDD

def tree : Tree 10 9 :=
  (.branch
    (.branch
      Generated.LeanHdd.SqliteS1024.Tile_01_00000004.tree
      Generated.LeanHdd.SqliteS1024.Tile_01_00000005.tree
    )
    (.branch
      Generated.LeanHdd.SqliteS1024.Tile_01_00000006.tree
      Generated.LeanHdd.SqliteS1024.Tile_01_00000007.tree
    )
  )

theorem route_Tile_01_00000004 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 131072) :
    tree.readRange (0 + off) count = Generated.LeanHdd.SqliteS1024.Tile_01_00000004.tree.readRange off count := by
  unfold tree
  rw [Tree.readRange_branch_left _ _ (off := 0 + off) _hn
    (by change 0 + off + count ≤ 262144; omega)]
  rw [Tree.readRange_branch_left _ _ (off := 0 + off) _hn
    (by change 0 + off + count ≤ 131072; omega)]
  all_goals simp only [Nat.zero_add]
  all_goals rfl

theorem route_Tile_01_00000005 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 131072) :
    tree.readRange (131072 + off) count = Generated.LeanHdd.SqliteS1024.Tile_01_00000005.tree.readRange off count := by
  unfold tree
  rw [Tree.readRange_branch_left _ _ (off := 131072 + off) _hn
    (by change 131072 + off + count ≤ 262144; omega)]
  rw [Tree.readRange_branch_right _ _ (off := 131072 + off) _hn
    (by change 131072 ≤ 131072 + off; omega),
    show capacity 10 7 = 131072 by decide,
    show 131072 + off - 131072 = 0 + off by omega]
  all_goals simp only [Nat.zero_add]
  all_goals rfl

theorem route_Tile_01_00000006 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 131072) :
    tree.readRange (262144 + off) count = Generated.LeanHdd.SqliteS1024.Tile_01_00000006.tree.readRange off count := by
  unfold tree
  rw [Tree.readRange_branch_right _ _ (off := 262144 + off) _hn
    (by change 262144 ≤ 262144 + off; omega),
    show capacity 10 8 = 262144 by decide,
    show 262144 + off - 262144 = 0 + off by omega]
  rw [Tree.readRange_branch_left _ _ (off := 0 + off) _hn
    (by change 0 + off + count ≤ 131072; omega)]
  all_goals simp only [Nat.zero_add]
  all_goals rfl

theorem route_Tile_01_00000007 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 131072) :
    tree.readRange (393216 + off) count = Generated.LeanHdd.SqliteS1024.Tile_01_00000007.tree.readRange off count := by
  unfold tree
  rw [Tree.readRange_branch_right _ _ (off := 393216 + off) _hn
    (by change 262144 ≤ 393216 + off; omega),
    show capacity 10 8 = 262144 by decide,
    show 393216 + off - 262144 = 131072 + off by omega]
  rw [Tree.readRange_branch_right _ _ (off := 131072 + off) _hn
    (by change 131072 ≤ 131072 + off; omega),
    show capacity 10 7 = 131072 by decide,
    show 131072 + off - 131072 = 0 + off by omega]
  all_goals simp only [Nat.zero_add]
  all_goals rfl

end Generated.LeanHdd.SqliteS1024.Tile_02_00000001
