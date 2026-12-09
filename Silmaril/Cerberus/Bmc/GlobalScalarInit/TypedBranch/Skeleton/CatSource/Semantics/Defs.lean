module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Defs

/-! Interpret the selected CAT roots in an extension of the Common RF valuation.
The extra functions are free interpretations checked by the actual equations,
not stipulated transitive closures or acceptance predicates. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics

open GuardBinding.Semantics.Decision (wireName)
open ExactRf.Semantics (Value evalWith evalTreeWith typeAt src primitive)

structure Valuation where
  rf : ExactRf.Semantics.Valuation
  relation : String → Nat → Nat → Bool
  clock : String → Nat → Int

abbrev Valuation.coClock (v : Valuation) := v.clock "co_clk!153"
abbrev Valuation.sbRfClock (v : Valuation) := v.clock "sb_rf!184"

def apply (v : Valuation) : PointerSupport.Semantics.Algebra Value := fun op name s args =>
  match op,args with
  | "false", [] => some (.bool false)
  | "lt", [.int a,.int b] => some (.bool (decide (a < b)))
  | "gt", [.int a,.int b] => some (.bool (decide (b < a)))
  | "uninterpreted", [.event i] =>
    if name == wireName "co_clk!153" then some (.int (v.coClock i))
    else if name == wireName "sb_rf!184" then some (.int (v.sbRfClock i))
    else ExactRf.Semantics.apply v.rf op name s args
  | "uninterpreted", [.event i,.event j] =>
    if name == wireName "po!152" then some (.bool (v.relation "po!152" i j))
    else if name == wireName "sb!183" then some (.bool (v.relation "sb!183" i j))
    else if name == wireName "hb!177" then some (.bool (v.relation "hb!177" i j))
    else if name == wireName "sw!178" then some (.bool (v.relation "sw!178" i j))
    else if name == wireName "hb!145" then some (.bool (v.relation "hb!145" i j))
    else if name == wireName "mo!176" then some (.bool (v.relation "mo!176" i j))
    else if name == wireName "fr!175" then some (.bool (v.relation "fr!175" i j))
    else if name == wireName "eco!174" then some (.bool (v.relation "eco!174" i j))
    else ExactRf.Semantics.apply v.rf op name s args
  | _,_ => ExactRf.Semantics.apply v.rf op name s args

def eval (v : Valuation) (c : Capture) := evalWith (apply v) c.rf.ast 40
def evalTree (v : Valuation) (c : Capture) := evalTreeWith (apply v) c.rf.ast 40

/-- Only actual installed roots must be true. In particular the mapping refs
are not additional assertions that their selected edges are true. -/
def Holds (v : Valuation) (c : Capture) : Prop :=
  ∀ e ∈ c.entries, e.slots.isSome = true → eval v c e.term = some (.bool true)

def checkHolds (v : Valuation) (c : Capture) : Bool :=
  c.entries.all fun e => !e.slots.isSome || decide (eval v c e.term = some (.bool true))

theorem holds_iff_check (v : Valuation) (c : Capture) : Holds v c ↔ checkHolds v c = true := by
  simp only [Holds, checkHolds, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  apply forall_congr'
  intro e
  cases e.slots.isSome <;> simp

structure Selected (v : Valuation) : Prop where
  guardSource : src v.rf 0 = 1
  guardValue : primitive v.rf 0 = .specified 17
  yesActive : v.rf.act 3 = true
  noInactive : v.rf.act 4 = false
  resultSource : src v.rf 1 = 3
  resultValue : primitive v.rf 1 = .specified 23
  forwardClock : v.coClock 1 < v.coClock 3
  forwardMo : v.relation "mo!176" 1 3 = true

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics
