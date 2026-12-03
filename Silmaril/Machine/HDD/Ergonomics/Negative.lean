module

public import Silmaril.Machine.HDD.Ergonomics.Tactic
import Silmaril.Machine.HDD.Ergonomics.RouteFacts
import Silmaril.Machine.HDD.Ergonomics.AmbiguousFacts

/-! Diagnostics for missing and ambiguous registry use. -/

namespace Silmaril.Machine.HDD.Ergonomics

open Silmaril.Machine.HDD

example {pageLog height : Nat} (left right : Tree pageLog height)
    {off count : Nat} (nonempty : count ≠ 0)
    (fits : off + count ≤ capacity pageLog height) :
    (Tree.branch left right).readRange off count = left.readRange off count := by
  fail_if_success hdd_route using definitelyMissing
  fail_if_success hdd_route
  rw [leftRange left right nonempty fits]

end Silmaril.Machine.HDD.Ergonomics
