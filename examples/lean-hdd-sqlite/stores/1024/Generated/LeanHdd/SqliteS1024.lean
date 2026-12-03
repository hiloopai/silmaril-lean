module

public import Silmaril.Machine.HDD.Thms
public import Generated.LeanHdd.SqliteS1024.Tile_02_00000000
public import Generated.LeanHdd.SqliteS1024.Tile_02_00000001
public import Generated.LeanHdd.SqliteS1024.Tile_02_00000002

@[expose] public section

namespace Generated.LeanHdd.SqliteS1024

open Silmaril Silmaril.Machine.HDD

def tree : Tree 10 11 :=
  (.branch
    (.branch
      Generated.LeanHdd.SqliteS1024.Tile_02_00000000.tree
      Generated.LeanHdd.SqliteS1024.Tile_02_00000001.tree
    )
    (.branch
      Generated.LeanHdd.SqliteS1024.Tile_02_00000002.tree
      .zero
    )
  )

theorem route_Tile_02_00000000 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 524288) :
    tree.readRange (0 + off) count = Generated.LeanHdd.SqliteS1024.Tile_02_00000000.tree.readRange off count := by
  unfold tree
  rw [Tree.readRange_branch_left _ _ (off := 0 + off) _hn
    (by change 0 + off + count ≤ 1048576; omega)]
  rw [Tree.readRange_branch_left _ _ (off := 0 + off) _hn
    (by change 0 + off + count ≤ 524288; omega)]
  all_goals simp only [Nat.zero_add]
  all_goals rfl

theorem route_Tile_02_00000001 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 524288) :
    tree.readRange (524288 + off) count = Generated.LeanHdd.SqliteS1024.Tile_02_00000001.tree.readRange off count := by
  unfold tree
  rw [Tree.readRange_branch_left _ _ (off := 524288 + off) _hn
    (by change 524288 + off + count ≤ 1048576; omega)]
  rw [Tree.readRange_branch_right _ _ (off := 524288 + off) _hn
    (by change 524288 ≤ 524288 + off; omega),
    show capacity 10 9 = 524288 by decide,
    show 524288 + off - 524288 = 0 + off by omega]
  all_goals simp only [Nat.zero_add]
  all_goals rfl

theorem route_Tile_02_00000002 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 524288) :
    tree.readRange (1048576 + off) count = Generated.LeanHdd.SqliteS1024.Tile_02_00000002.tree.readRange off count := by
  unfold tree
  rw [Tree.readRange_branch_right _ _ (off := 1048576 + off) _hn
    (by change 1048576 ≤ 1048576 + off; omega),
    show capacity 10 10 = 1048576 by decide,
    show 1048576 + off - 1048576 = 0 + off by omega]
  rw [Tree.readRange_branch_left _ _ (off := 0 + off) _hn
    (by change 0 + off + count ≤ 524288; omega)]
  all_goals simp only [Nat.zero_add]
  all_goals rfl

theorem zero_00001536_09 (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 524288) :
    tree.readRange (1572864 + off) count = KBytes.zeros count := by
  unfold tree
  rw [Tree.readRange_branch_right _ _ (off := 1572864 + off) _hn
    (by change 1048576 ≤ 1572864 + off; omega),
    show capacity 10 10 = 1048576 by decide,
    show 1572864 + off - 1048576 = 524288 + off by omega]
  rw [Tree.readRange_branch_right _ _ (off := 524288 + off) _hn
    (by change 524288 ≤ 524288 + off; omega),
    show capacity 10 9 = 524288 by decide,
    show 524288 + off - 524288 = 0 + off by omega]
  all_goals simp only [Nat.zero_add]
  rw [Tree.readRange_zero, Nat.min_eq_left]
  change count ≤ 524288 - off
  omega

def fileLength : Nat := 1208128

def file : File 10 :=
  ⟨11, fileLength, tree, by decide⟩

theorem length_toList : file.toList.length = fileLength :=
  File.length_toList file

theorem readRange_inFile {off count : Nat} (hn : count ≠ 0)
    (h : off + count ≤ fileLength) : file.readRange off count = tree.readRange off count :=
  File.readRange_eq_root file hn h

theorem readRange_eof {off : Nat} (h : fileLength ≤ off) (count : Nat) :
    file.readRange off count = KBytes.empty :=
  File.readRange_eof file h count

theorem readByte_eof {off : Nat} (h : fileLength ≤ off) : file.readByte off = 0 :=
  File.readByte_eof file h

end Generated.LeanHdd.SqliteS1024
