module

public import Silmaril.Machine.HDD.Ergonomics.Tactic
import Silmaril.Machine.HDD.Ergonomics.RouteFacts

@[expose] public section

namespace Silmaril.Machine.HDD.Ergonomics

open Silmaril.Machine.HDD

example {pageLog height : Nat} (left right : Tree pageLog height)
    {off count : Nat} (nonempty : count ≠ 0)
    (fits : off + count ≤ capacity pageLog height) :
    (Tree.branch left right).readRange off count = left.readRange off count := by
  hdd_route using leftRange

example {pageLog height : Nat} (left right : Tree pageLog height)
    {off count : Nat} (nonempty : count ≠ 0)
    (fits : off + count ≤ capacity pageLog height) :
    (Tree.branch left right).readRange off count = left.readRange off count := by
  hdd_route

end Silmaril.Machine.HDD.Ergonomics
