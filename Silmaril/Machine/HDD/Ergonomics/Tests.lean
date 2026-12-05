module

public import Silmaril.Machine.HDD.Ergonomics.Tactic
import Silmaril.Machine.HDD.Ergonomics.RouteFacts
import Silmaril.Machine.HDD.Ergonomics.ContainedFacts

@[expose] public section

namespace Silmaril.Machine.HDD.Ergonomics

open Silmaril.Machine.HDD

example {pageLog height : Nat} (left right : Tree pageLog height)
    {off count : Nat} (nonempty : count ≠ 0)
    (fits : off + count ≤ capacity pageLog height) :
    (Tree.branch left right).readRange off count = left.readRange off count := by
  rw [leftRange left right nonempty fits]

example {pageLog height : Nat} (left right : Tree pageLog height)
    {off count : Nat} (nonempty : count ≠ 0)
    (fits : off + count ≤ capacity pageLog height) :
    (Tree.branch left right).readRange off count = left.readRange off count := by
  rw [leftRange left right nonempty fits]

example (off count : Nat) (nonempty : count ≠ 0) (fits : off + count ≤ 1024) :
    sourceTree.readRange (11264 + off) count =
      (Sector.toBytes sourceSector).readClipped off count := by
  hdd_slice using [source_route_root, source_route_h3, source_route_h3_to_h2,
    source_route_h2, source_route_h1, source_route_leaf]

end Silmaril.Machine.HDD.Ergonomics
