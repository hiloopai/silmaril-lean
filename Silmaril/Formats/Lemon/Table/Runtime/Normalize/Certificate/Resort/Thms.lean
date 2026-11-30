module
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Resort.Defs
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Thms
import Silmaril.Proofs.Formats.Lemon.Normalization.Resort

namespace Silmaril.Formats.Lemon.Table.Runtime.Normalization.Resort

open Silmaril.Formats.Lemon.Semantics.Replay (Input)

public theorem Order.checkRange_relabel (resort : Order) (grammar : Grammar)
    (source : Array (List LogicalCell)) (order : StateOrder) (lookup : Nat → Option (List LogicalCell))
    (lookup_eq : ∀ i, source[i]? = lookup i) (data : Input) (start count : Nat) :
    resort.checkRange grammar (order.relabel source) data start count =
      resort.checkRangeUsing grammar order.toSource.size (order.rowAt lookup) data start count := by
  rw [Order.checkRange, order.relabel_get source lookup lookup_eq]
  simp [StateOrder.relabel]

public theorem Rank.Before.trans {a b c : Rank} (ab : a.Before b) (bc : b.Before c) :
    a.Before c :=
  Proofs.Formats.Lemon.Normalization.Resort.before_trans ab bc

/-- Every position of the original and resorted orders is checked, including
the automatically removed suffix. -/
public theorem Exact.of_check {order : Order} {grammar : Grammar} {logical : Array (List LogicalCell)}
    {data : Input} {count : Nat} (shape : order.checkShape grammar logical = true)
    (covered : logical.size ≤ 32 * count)
    (checked : order.checkBlocks grammar logical data count = true) :
    Exact order grammar logical data :=
  Proofs.Formats.Lemon.Normalization.Resort.of_check shape covered checked

/-- All noninitial positions are in descending rank order. -/
public theorem Exact.before_of_lt {order : Order} {grammar : Grammar} {logical : Array (List LogicalCell)}
    {data : Input} (exactOrder : Exact order grammar logical data) {i j : Nat}
    (positive : 0 < i) (lt : i < j) (inside : j < logical.size) :
    order.before grammar logical i j :=
  Proofs.Formats.Lemon.Normalization.Resort.before_of_lt exactOrder positive lt inside

/-- The certified retained count is the result of the tail-elision loop. -/
public theorem Exact.cutoff_eq {order : Order} {grammar : Grammar} {logical : Array (List LogicalCell)}
    {data : Input} (checked : Exact order grammar logical data) :
    cutoff (order.auto grammar logical) logical.size = order.retained.size :=
  Proofs.Formats.Lemon.Normalization.Resort.cutoff_eq checked

/-- The certificate identifies the exact retained sequence of logical IDs. -/
public theorem Exact.retained_eq {order : Order} {grammar : Grammar} {logical : Array (List LogicalCell)}
    {data : Input} (checked : Exact order grammar logical data) :
    order.retained.toList =
      order.sorted.toRuntime.toList.take (cutoff (order.auto grammar logical) logical.size) := by
  rw [checked.cutoff_eq]
  exact checked.retained.2.2

end Silmaril.Formats.Lemon.Table.Runtime.Normalization.Resort
