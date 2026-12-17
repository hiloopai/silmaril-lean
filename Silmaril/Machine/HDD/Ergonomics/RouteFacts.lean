module

public import Silmaril.Machine.HDD.Thms
public import Silmaril.Machine.HDD.Ergonomics.Tactic

/-! A tiny independently importable route-fact module used by the ergonomics tests.
Generated stores can put the same attribute on their own route declarations. -/

@[expose] public section

namespace Silmaril.Machine.HDD.Ergonomics

open Silmaril.Machine.HDD

@[hdd_fact] theorem leftRange {pageLog height : Nat} (left right : Tree pageLog height)
    {off count : Nat} (nonempty : count ≠ 0)
    (fits : off + count ≤ capacity pageLog height) :
    (Tree.branch left right).readRange off count = left.readRange off count :=
  Tree.readRange_branch_left left right nonempty fits

end Silmaril.Machine.HDD.Ergonomics
