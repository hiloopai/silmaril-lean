module

public import Silmaril.Machine.HDD.Ergonomics.RouteFacts

@[hdd_fact] theorem Silmaril.Machine.HDD.Ergonomics.alternateLeftRange {pageLog height : Nat}
    (left right : Silmaril.Machine.HDD.Tree pageLog height) {off count : Nat}
    (nonempty : count ≠ 0) (fits : off + count ≤ Silmaril.Machine.HDD.capacity pageLog height) :
    (Silmaril.Machine.HDD.Tree.branch left right).readRange off count = left.readRange off count :=
  Silmaril.Machine.HDD.Tree.readRange_branch_left left right nonempty fits
