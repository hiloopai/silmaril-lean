module
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Defs

namespace Silmaril.Formats.Lemon.Table.Runtime.Normalization.Resort

open Silmaril.Formats.Lemon.Semantics.Replay (Input)

@[expose] public section

/-- Ranking after default removal and action substitution. The counts
include each surviving action in the row. -/
structure Rank where
  gotos : Nat
  terminals : Nat
  oldIndex : Nat

def Rank.Before (left right : Rank) : Prop :=
  right.gotos < left.gotos ∨
    left.gotos = right.gotos ∧
      (right.terminals < left.terminals ∨
        left.terminals = right.terminals ∧ right.oldIndex < left.oldIndex)

instance (left right : Rank) : Decidable (left.Before right) :=
  inferInstanceAs (Decidable (_ < _ ∨ _ = _ ∧ (_ < _ ∨ _ = _ ∧ _ < _)))

def rankUsing (grammar : Grammar) (logical : Nat → Option (List LogicalCell)) (original : StateOrder)
    (state : Nat) : Rank :=
  let cells := (((logical state).map (prepareRow grammar)).getD default).cells
  let terminals := cells.countP fun
    | (.terminal _, _) => true
    | (.nonterminal _, _) => false
  ⟨cells.length - terminals, terminals, original.toSource[state]!⟩

/-- Both maps enumerate sparse logical states. Their source indices are the
original Lemon discovery positions and the positions after resorting. -/
structure Order where
  original : StateOrder
  sorted : StateOrder
  retained : Array Nat

def Order.autoUsing (order : Order) (grammar : Grammar) (logical : Nat → Option (List LogicalCell))
    (position : Nat) : Option RuleId :=
  (logical order.sorted.toRuntime[position]!).bind fun row => (prepareRow grammar row).autoReduce

def Order.auto (order : Order) (grammar : Grammar) (logical : Array (List LogicalCell))
    (position : Nat) : Option RuleId :=
  order.autoUsing grammar (fun index => logical[index]?) position

def Order.beforeUsing (order : Order) (grammar : Grammar) (logical : Nat → Option (List LogicalCell))
    (left right : Nat) : Prop :=
  (rankUsing grammar logical order.original order.sorted.toRuntime[left]!).Before
    (rankUsing grammar logical order.original order.sorted.toRuntime[right]!)

instance (order : Order) (grammar : Grammar) (logical : Nat → Option (List LogicalCell))
    (left right : Nat) : Decidable (order.beforeUsing grammar logical left right) :=
  inferInstanceAs (Decidable (Rank.Before _ _))

def Order.before (order : Order) (grammar : Grammar) (logical : Array (List LogicalCell))
    (left right : Nat) : Prop :=
  order.beforeUsing grammar (fun index => logical[index]?) left right

def Order.checkShape (order : Order) (grammar : Grammar) (logical : Array (List LogicalCell)) : Bool :=
  order.original.checkShape logical.size && order.sorted.checkShape logical.size &&
    decide (0 < order.retained.size ∧ order.retained.size ≤ logical.size ∧
      order.retained.toList = order.sorted.toRuntime.toList.take order.retained.size) &&
    (order.retained.size == 1 ||
      (order.auto grammar logical (order.retained.size - 1)).isNone)

def Order.checkPositionUsing (order : Order) (grammar : Grammar) (logical : Nat → Option (List LogicalCell))
    (data : Input) (position : Nat) : Bool :=
  let keep := order.retained.size
  let state := order.sorted.toRuntime[position]!
  order.original.checkIndex position && order.sorted.checkIndex position &&
    decide ((data.state state).isSome = decide (position < keep)) &&
    (decide (position < keep) || (order.autoUsing grammar logical position).isSome) &&
    (decide (position ≤ 1) || decide (order.beforeUsing grammar logical (position - 1) position))

def Order.checkPosition (order : Order) (grammar : Grammar) (logical : Array (List LogicalCell))
    (data : Input) (position : Nat) : Bool :=
  order.checkPositionUsing grammar (fun index => logical[index]?) data position

def Order.checkRangeUsing (order : Order) (grammar : Grammar) (length : Nat)
    (logical : Nat → Option (List LogicalCell)) (data : Input) (start count : Nat) : Bool :=
  (List.range' start count).all fun position =>
    if position < length then order.checkPositionUsing grammar logical data position else true

def Order.checkRange (order : Order) (grammar : Grammar) (logical : Array (List LogicalCell))
    (data : Input) (start count : Nat) : Bool :=
  order.checkRangeUsing grammar logical.size (fun index => logical[index]?) data start count

def Order.checkBlocks (order : Order) (grammar : Grammar) (logical : Array (List LogicalCell))
    (data : Input) : Nat → Bool
  | 0 => true
  | n + 1 => order.checkBlocks grammar logical data n &&
      order.checkRange grammar logical data (32 * n) 32

/-- The countdown used after sorting. Inspect the last remaining position,
drop it if it auto-reduces, and always preserve position zero. -/
def cutoff (auto : Nat → Option RuleId) : Nat → Nat
  | 0 => 0
  | n + 1 => if n = 0 then 1 else if (auto n).isSome then cutoff auto n else n + 1

/-- The lexicographic ranking begins after state zero. Resorting keeps
exactly the prefix before the maximal removable auto-reduction suffix. -/
structure Exact (order : Order) (grammar : Grammar) (logical : Array (List LogicalCell))
    (data : Input) : Prop where
  original : order.original.Exact logical.size
  sorted : order.sorted.Exact logical.size
  retained : 0 < order.retained.size ∧ order.retained.size ≤ logical.size ∧
    order.retained.toList = order.sorted.toRuntime.toList.take order.retained.size
  ordered : ∀ position, 1 < position → position < logical.size →
    order.before grammar logical (position - 1) position
  present : ∀ position < logical.size,
    (data.state order.sorted.toRuntime[position]!).isSome = decide (position < order.retained.size)
  removed : ∀ position < logical.size, order.retained.size ≤ position →
    (order.auto grammar logical position).isSome = true
  stop : order.retained.size = 1 ∨
    (order.auto grammar logical (order.retained.size - 1)).isNone = true

end

end Silmaril.Formats.Lemon.Table.Runtime.Normalization.Resort
