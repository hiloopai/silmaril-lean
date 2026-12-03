module

public import Silmaril.Machine.HDD.Thms
public import Generated.LeanHdd.SqliteS4096.Leaf_00000036

@[expose] public section

namespace Generated.LeanHdd.SqliteS4096.Tile_01_00000009

open Silmaril Silmaril.Machine.HDD

def tree : Tree 12 5 :=
  (.branch
    (.branch
      Generated.LeanHdd.SqliteS4096.Leaf_00000036.tree
      .zero
    )
    .zero
  )

theorem route_Leaf_00000036 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 32768) :
    tree.readRange (0 + off) count = Generated.LeanHdd.SqliteS4096.Leaf_00000036.tree.readRange off count := by
  unfold tree
  rw [Tree.readRange_branch_left _ _ (off := 0 + off) _hn
    (by change 0 + off + count ≤ 65536; omega)]
  rw [Tree.readRange_branch_left _ _ (off := 0 + off) _hn
    (by change 0 + off + count ≤ 32768; omega)]
  all_goals simp only [Nat.zero_add]
  all_goals rfl

theorem zero_00000296_03 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 32768) :
    tree.readRange (32768 + off) count = KBytes.zeros count := by
  unfold tree
  rw [Tree.readRange_branch_left _ _ (off := 32768 + off) _hn
    (by change 32768 + off + count ≤ 65536; omega)]
  rw [Tree.readRange_branch_right _ _ (off := 32768 + off) _hn
    (by change 32768 ≤ 32768 + off; omega),
    show capacity 12 3 = 32768 by decide,
    show 32768 + off - 32768 = 0 + off by omega]
  all_goals simp only [Nat.zero_add]
  rw [Tree.readRange_zero, Nat.min_eq_left]
  change count ≤ 32768 - off
  omega

theorem zero_00000304_04 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 65536) :
    tree.readRange (65536 + off) count = KBytes.zeros count := by
  unfold tree
  rw [Tree.readRange_branch_right _ _ (off := 65536 + off) _hn
    (by change 65536 ≤ 65536 + off; omega),
    show capacity 12 4 = 65536 by decide,
    show 65536 + off - 65536 = 0 + off by omega]
  all_goals simp only [Nat.zero_add]
  rw [Tree.readRange_zero, Nat.min_eq_left]
  change count ≤ 65536 - off
  omega

end Generated.LeanHdd.SqliteS4096.Tile_01_00000009
