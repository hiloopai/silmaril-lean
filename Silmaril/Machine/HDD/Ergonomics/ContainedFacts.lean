module

public import Silmaril.Machine.HDD.Ergonomics.Tactic

/-! A minimum copy of the five route steps used by the real 1 KiB fixture's
`source_00000107_00` proof. The names and offsets follow the fixture registry, while the
small tree is local to this module so the generator and fixture branches remain untouched. -/

@[expose] public section

namespace Silmaril.Machine.HDD.Ergonomics

open Silmaril.Machine.HDD

def sourceSector : Sector 10 := PackedNat.zero

def sourceLeaf : Tree 10 0 := .leaf sourceSector
def sourceH1 : Tree 10 1 := .branch .zero sourceLeaf
def sourceH2 : Tree 10 2 := .branch .zero sourceH1
def sourceH3 : Tree 10 3 := .branch sourceH2 .zero
def sourceH4 : Tree 10 4 := .branch .zero sourceH3
def sourceTree : Tree 10 5 := .branch sourceH4 .zero

@[hdd_fact] theorem source_route_root (off count : Nat) (hn : count ≠ 0)
    (h : off + count ≤ 1024) :
    sourceTree.readRange (11264 + off) count = sourceH4.readRange (11264 + off) count := by
  unfold sourceTree
  apply Tree.readRange_branch_left
  · exact hn
  · rw [show capacity 10 4 = 16384 by decide]
    omega

@[hdd_fact] theorem source_route_h3 (off count : Nat) (hn : count ≠ 0)
    (_h : off + count ≤ 1024) :
    sourceH4.readRange (11264 + off) count = sourceH3.readRange (3072 + off) count := by
  unfold sourceH4
  rw [Tree.readRange_branch_right _ _ hn
    (by rw [show capacity 10 3 = 8192 by decide]; omega)]
  rw [show capacity 10 3 = 8192 by decide]
  have he : 11264 + off - 8192 = 3072 + off := by omega
  rw [he]

@[hdd_fact] theorem source_route_h3_to_h2 (off count : Nat) (hn : count ≠ 0)
    (_h : off + count ≤ 1024) :
    sourceH3.readRange (3072 + off) count = sourceH2.readRange (3072 + off) count := by
  unfold sourceH3
  rw [Tree.readRange_branch_left _ _ hn
    (by rw [show capacity 10 2 = 4096 by decide]; omega)]

@[hdd_fact] theorem source_route_h2 (off count : Nat) (hn : count ≠ 0)
    (_h : off + count ≤ 1024) :
    sourceH2.readRange (3072 + off) count = sourceH1.readRange (1024 + off) count := by
  unfold sourceH2
  rw [Tree.readRange_branch_right _ _ hn
    (by rw [show capacity 10 1 = 2048 by decide]; omega)]
  rw [show capacity 10 1 = 2048 by decide]
  have he : 3072 + off - 2048 = 1024 + off := by omega
  rw [he]

@[hdd_fact] theorem source_route_h1 (off count : Nat) (hn : count ≠ 0)
    (_h : off + count ≤ 1024) :
    sourceH1.readRange (1024 + off) count = sourceLeaf.readRange off count := by
  unfold sourceH1
  rw [Tree.readRange_branch_right _ _ hn
    (by rw [show capacity 10 0 = 1024 by decide]; omega)]
  rw [show capacity 10 0 = 1024 by decide]
  have he : 1024 + off - 1024 = off := by omega
  rw [he]

@[hdd_fact] theorem source_route_leaf (off count : Nat) (_hn : count ≠ 0)
    (_h : off + count ≤ 1024) :
    sourceLeaf.readRange off count = (Sector.toBytes sourceSector).readClipped off count := by
  simp [sourceLeaf, Tree.readRange]

end Silmaril.Machine.HDD.Ergonomics
