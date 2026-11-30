module
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Defs
import Silmaril.Proofs.Formats.Lemon.Normalization.Certificate

namespace Silmaril.Formats.Lemon.Table.Runtime.Normalization

open Silmaril.Formats.Lemon.Semantics.Replay (Input)

/-- Replay both inverses of the logical state permutation and its initial index. -/
public theorem StateOrder.Exact.of_check {order : StateOrder} {count : Nat}
    (checked : order.check count = true) : order.Exact count :=
  Proofs.Formats.Lemon.Normalization.state_order_of_check checked

public theorem StateOrder.Exact.of_checks {order : StateOrder} {count : Nat}
    (shape : order.checkShape count = true)
    (roundtrips : ∀ index < count, order.checkIndex index = true) : order.Exact count :=
  Proofs.Formats.Lemon.Normalization.state_order_of_checks shape roundtrips

public theorem StateOrder.Exact.of_blocks {order : StateOrder} {size count : Nat}
    (shape : order.checkShape size = true) (covered : size ≤ 32 * count)
    (checked : order.checkBlocks size count = true) : order.Exact size :=
  Proofs.Formats.Lemon.Normalization.state_order_of_blocks shape covered checked

/-- At a translated state index, preserve the ordered cells and translate
every shift target by the same state permutation. -/
public theorem StateOrder.relabel_at {order : StateOrder} {source : Array (List LogicalCell)}
    (exactOrder : order.Exact source.size) {index runtime : Nat}
    (target : order.toRuntime[index]? = some runtime) :
    (order.relabel source)[runtime]? =
      source[index]?.map (List.map fun (key, action) => (key, order.relabelAction action)) :=
  Proofs.Formats.Lemon.Normalization.relabel_at exactOrder target

public theorem StateOrder.relabel_get (order : StateOrder) (source : Array (List LogicalCell))
    (lookup : Nat → Option (List LogicalCell)) (lookup_eq : ∀ i, source[i]? = lookup i) :
    (fun index => (order.relabel source)[index]?) = order.rowAt lookup :=
  Proofs.Formats.Lemon.Normalization.relabel_get order source lookup lookup_eq

public theorem checkRange_relabel (grammar : Grammar) (symbols : List Key)
    (source : Array (List LogicalCell)) (order : StateOrder) (lookup : Nat → Option (List LogicalCell))
    (lookup_eq : ∀ i, source[i]? = lookup i) (data : Input) (start count : Nat) :
    checkRange grammar symbols (order.relabel source) data start count =
      checkRangeUsing grammar symbols order.toSource.size (order.rowAt lookup) data start count := by
  rw [checkRange, order.relabel_get source lookup lookup_eq]
  simp [StateOrder.relabel]

/-- The wildcard disables a default. A chosen rule has maximum frequency,
and every eligible occurrence before its first winning position has strictly
smaller frequency. -/
public theorem defaultChoice_spec {grammar : Grammar} {ordered : List LogicalCell} {id : RuleId}
    (chosen : defaultChoice grammar ordered = some id) :
    ordered.any (onWildcard grammar) = false ∧
      let rules := eligibleRules grammar ordered
      (∀ rival ∈ rules, frequency rules rival ≤ frequency rules id) ∧
      ∃ before after, rules = before ++ id :: after ∧
        ∀ earlier ∈ before, frequency rules earlier < frequency rules id :=
  Proofs.Formats.Lemon.Normalization.default_choice_spec chosen

public theorem defaultChoice_none_iff {grammar : Grammar} {ordered : List LogicalCell} :
    defaultChoice grammar ordered = none ↔
      ordered.any (onWildcard grammar) = true ∨ eligibleRules grammar ordered = [] :=
  Proofs.Formats.Lemon.Normalization.default_choice_none

/-- Compression removes exactly the reductions by the selected occurrence. -/
public theorem mem_residual_iff {selected : Option RuleId} {ordered : List LogicalCell}
    {key : Key} {action : Action} :
    (key, action) ∈ residual selected ordered ↔
      (key, action) ∈ ordered ∧ ∀ id, action = .reduce id → selected ≠ some id :=
  Proofs.Formats.Lemon.Normalization.mem_residual_iff

/-- A successful check reconstructs the full chain of copied goto actions
from actual auto-reductions in the exposed logical row. -/
public theorem GotoReplay.of_check {grammar : Grammar} {lookup : String → Option Decision}
    {rhs : String} {initial result : Decision} {steps : List FoldStep}
    (checked : checkGoto grammar lookup rhs initial steps result = true) :
    GotoReplay grammar lookup rhs initial steps result :=
  Proofs.Formats.Lemon.Normalization.goto_of_check checked

/-- One checked window establishes the exact normalized decisions of its
logical rows. The full-image theorem supplies the separate global boundary. -/
public theorem checkRange_sound {grammar : Grammar} {symbols : List Key}
    {logical : Array (List LogicalCell)} {data : Input} {start count index : Nat}
    (checked : checkRange grammar symbols logical data start count = true)
    (lower : start ≤ index) (upper : index < start + count) (inside : index < logical.size) :
    LogicalRow grammar symbols logical.size logical[index] ∧
      rowImage grammar (prepare grammar logical) data index :=
  Proofs.Formats.Lemon.Normalization.range_of_check checked lower upper inside

/-- A complete finite replay gives the normalized image of the supplied
precedence-resolved logical rows, including missing states and direct cells. -/
public theorem Image.of_check {grammar : Grammar} {symbols : List Key}
    {logical : Array (List LogicalCell)} {data : Input} {count : Nat}
    (shape : checkShape logical.size symbols data = true) (folds : checkFoldScope data = true)
    (covered : logical.size ≤ 32 * count)
    (checked : checkBlocks grammar symbols logical data count = true) :
    Image grammar symbols logical data :=
  Proofs.Formats.Lemon.Normalization.image_of_check shape folds covered checked

end Silmaril.Formats.Lemon.Table.Runtime.Normalization
