module

public import Silmaril.Machine.HDD.Thms
public import Generated.LeanHdd.SqliteS1024.Leaf_00000020
public import Generated.LeanHdd.SqliteS1024.Leaf_00000021
public import Generated.LeanHdd.SqliteS1024.Leaf_00000022
public import Generated.LeanHdd.SqliteS1024.Leaf_00000023

@[expose] public section

namespace Generated.LeanHdd.SqliteS1024.Tile_01_00000005

open Silmaril Silmaril.Machine.HDD

def tree : Tree 10 7 :=
  (.branch
    (.branch
      Generated.LeanHdd.SqliteS1024.Leaf_00000020.tree
      Generated.LeanHdd.SqliteS1024.Leaf_00000021.tree
    )
    (.branch
      Generated.LeanHdd.SqliteS1024.Leaf_00000022.tree
      Generated.LeanHdd.SqliteS1024.Leaf_00000023.tree
    )
  )

theorem route_Leaf_00000020 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 32768) :
    tree.readRange (0 + off) count = Generated.LeanHdd.SqliteS1024.Leaf_00000020.tree.readRange off count := by
  unfold tree
  rw [Tree.readRange_branch_left _ _ (off := 0 + off) _hn
    (by change 0 + off + count ≤ 65536; omega)]
  rw [Tree.readRange_branch_left _ _ (off := 0 + off) _hn
    (by change 0 + off + count ≤ 32768; omega)]
  all_goals simp only [Nat.zero_add]
  all_goals rfl

theorem route_Leaf_00000021 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 32768) :
    tree.readRange (32768 + off) count = Generated.LeanHdd.SqliteS1024.Leaf_00000021.tree.readRange off count := by
  unfold tree
  rw [Tree.readRange_branch_left _ _ (off := 32768 + off) _hn
    (by change 32768 + off + count ≤ 65536; omega)]
  rw [Tree.readRange_branch_right _ _ (off := 32768 + off) _hn
    (by change 32768 ≤ 32768 + off; omega),
    show capacity 10 5 = 32768 by decide,
    show 32768 + off - 32768 = 0 + off by omega]
  all_goals simp only [Nat.zero_add]
  all_goals rfl

theorem route_Leaf_00000022 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 32768) :
    tree.readRange (65536 + off) count = Generated.LeanHdd.SqliteS1024.Leaf_00000022.tree.readRange off count := by
  unfold tree
  rw [Tree.readRange_branch_right _ _ (off := 65536 + off) _hn
    (by change 65536 ≤ 65536 + off; omega),
    show capacity 10 6 = 65536 by decide,
    show 65536 + off - 65536 = 0 + off by omega]
  rw [Tree.readRange_branch_left _ _ (off := 0 + off) _hn
    (by change 0 + off + count ≤ 32768; omega)]
  all_goals simp only [Nat.zero_add]
  all_goals rfl

theorem route_Leaf_00000023 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 32768) :
    tree.readRange (98304 + off) count = Generated.LeanHdd.SqliteS1024.Leaf_00000023.tree.readRange off count := by
  unfold tree
  rw [Tree.readRange_branch_right _ _ (off := 98304 + off) _hn
    (by change 65536 ≤ 98304 + off; omega),
    show capacity 10 6 = 65536 by decide,
    show 98304 + off - 65536 = 32768 + off by omega]
  rw [Tree.readRange_branch_right _ _ (off := 32768 + off) _hn
    (by change 32768 ≤ 32768 + off; omega),
    show capacity 10 5 = 32768 by decide,
    show 32768 + off - 32768 = 0 + off by omega]
  all_goals simp only [Nat.zero_add]
  all_goals rfl

end Generated.LeanHdd.SqliteS1024.Tile_01_00000005
