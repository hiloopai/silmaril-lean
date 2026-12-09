module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified

open OpenCall (Program Function ResultRel callExpr seq)

/-- Finite certificates for substituted, state-preserving code. A call uses
both actual table entries and certifies the applied bodies. Let continuations
are certified at every related return pair. -/
inductive PurePlan (target source : Program) (results : ResultRel) :
    Source.Expr → Source.Expr → Prop
  | result {v w : Source.Result} : results v w → PurePlan target source results v.toExpr w.toExpr
  | sourceLet {a b : Source.Expr} (r : Source.Result) :
      PurePlan target source results a b → PurePlan target source results a (seq r.toExpr b)
  | targetLet {a b : Source.Expr} (r : Source.Result) :
      PurePlan target source results a b → PurePlan target source results (seq r.toExpr a) b
  | call {name : String} {fnT fnS : Function} {v w : Source.Result} :
      target name = some fnT → source name = some fnS → results v w →
      PurePlan target source results (fnT.apply v) (fnS.apply w) →
      PurePlan target source results (callExpr name v) (callExpr name w)
  | bind {binder : Option String} {a b k l : Source.Expr} :
      PurePlan target source results a b →
      (∀ v w, results v w → PurePlan target source results (k.bindResult binder v) (l.bindResult binder w)) →
      PurePlan target source results (.letE binder a k) (.letE binder b l)

/-- A reusable certificate for one installed name, for every related argument. -/
structure Installed (target source : Program) (results : ResultRel) (name : String) : Prop where
  bodies : ∃ fnT fnS, target name = some fnT ∧ source name = some fnS ∧
    ∀ v w, results v w → PurePlan target source results (fnT.apply v) (fnS.apply w)

/-- Certificates at the two call sites of the transformation. -/
structure PureCalls (target source : Program) (results : ResultRel) : Prop where
  f : Installed target source results "f"
  g : Installed target source results "g"

/-- Physical evaluation contexts that resume in state-preserving code.
The hole itself may allocate, write, protect, and free. -/
inductive Wrapper (target source : Program) (results : ResultRel) : Source.Frame → Source.Frame → Prop
  | letRhs {binder : Option String} {k l : Source.Expr} :
      (∀ v w, results v w → PurePlan target source results (k.bindResult binder v) (l.bindResult binder w)) →
      Wrapper target source results (.letRhs binder k) (.letRhs binder l)
  | callR {name : String} {fnT fnS : Function} :
      target name = some fnT → source name = some fnS →
      (∀ v w, results v w → PurePlan target source results (fnT.apply v) (fnS.apply w)) →
      Wrapper target source results (.callR (.val [.function name])) (.callR (.val [.function name]))

/-- Actual lookup and application of main on poison expose the closing
context around the allocation and Example 18 body. -/
@[expose] def MainLookup (table : Program) (frames : List Source.Frame) (target : Bool) : Prop :=
  ∃ fn, table "main" = some fn ∧ fn.apply (.val [.poison]) = Source.fill frames (EmptyMain.body target)

/-- Give the f/g contracts at the caller model chosen by physical allocation.
The model includes the referent, fresh caller cell, and installed tables. -/
@[expose] def CallsAtEntry (target source : Program) : Prop :=
  ∀ block, Entry.Allocation.FreshBlock EmptyMain.prepared.heap block →
    LocalCalls (Entry.Scheduled.model target source EmptyMain.noWrites Eq Eq EmptyMain.view
      EmptyMain.owners EmptyMain.prepared EmptyMain.referent.location EmptyMain.referent.tag
      block EmptyMain.fArg EmptyMain.fArg EmptyMain.gArg EmptyMain.gArg)

/-- Finite physical observations from the literal empty-main pools. -/
structure Adequacy (target source : Program) : Prop where
  safe : Concurrent.PoolSafe (Entry.Scheduled.Step target) EmptyMain.start
  returns : ∀ {schedule : List Nat} {last : Pool} {value : Source.Result},
    Concurrent.PoolSteps (Entry.Scheduled.Step target) EmptyMain.start schedule last →
    last.threads[0]? = some (.inr value) →
    ∃ schedule' last', Concurrent.PoolSteps (Entry.Scheduled.Step source) EmptyMain.start schedule' last' ∧
      last'.threads[0]? = some (.inr value)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified
