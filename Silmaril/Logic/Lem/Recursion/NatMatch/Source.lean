module

public import Silmaril.Logic.Lem.Recursion.Source.Batch
public import Silmaril.Logic.Lem.Recursion.NatMatch.Thms
public import Silmaril.Logic.Lem.Recursion.Spine.Source
public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs

/-! # Source correspondence for ordered, exhaustive natural number matches -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Core
open Elaboration (Scope World DeclPremise Publication)

abbrev Row := Surface.Pattern × Surface.Expr

/-- Only the builtin type constructor nat authorizes a wrapped
literal or parameter here. The original syntax remains in the split. -/
def isNat (ns : Elaboration.Namespace) : Surface.TypeNode → Bool
  | .app p [] => decide (Elaboration.BuiltinNat ns p)
  | _ => false

theorem isNat_sound {t ns} (h : isNat ns t) (ps : List String) :
    Elaboration.TypeIn ns ps t .nat := by
  unfold isNat at h
  split at h <;> first | exact .nat (of_decide_eq_true h) | contradiction

def parameter (ns : Elaboration.Namespace) : Surface.ExprNode → Option Surface.Name
  | .ident ⟨x, []⟩ => some x
  | .typed ⟨_, .ident ⟨x, []⟩⟩ t => if isNat ns t.val then some x else none
  | _ => none

def literal (ns : Elaboration.Namespace) : Surface.Pattern → Option Nat
  | ⟨_, .lit (.num _ j)⟩ => some j
  | ⟨_, .typed ⟨_, .lit (.num _ j)⟩ t⟩ => if isNat ns t.val then some j else none
  | _ => none

def offset : Surface.Pattern → Option (String × Nat)
  | ⟨_, .add x k⟩ | ⟨_, .paren ⟨_, .add x k⟩⟩ => some (x.val, k)
  | _ => none

/-- Disjoint cases on Core nat. The last row binds exactly the
remainder. The arguments, their annotations and the row order survive. -/
structure Split (s : Scope) (b : Source.Binding) (k : Kind) (count : Nat := k.arity) where
  args : List Surface.Pattern
  base : Fin k.offset → Row
  step : Row
  pred : String
  head : ∃ f, b.head = .function f args
  shape : ∃ e x, b.body.val = .cases (some e) (List.ofFn base ++ [step]) ∧
    parameter s.visible e.val = some x ∧ args[k.index]?.bind Spine.binder = some x.val
  arity : args.length = count
  simple : ∀ p ∈ args, (Spine.binder p).isSome
  distinct : (Source.name b :: pred :: args.filterMap Spine.binder).Nodup
  binders : ∀ x ∈ pred :: args.filterMap Spine.binder, s.visible.constructorAt [x] = none
  literals : ∀ i, literal s.visible (base i).1 = some i.val
  offsetEq : offset step.1 = some (pred, k.offset)

variable {w : World} {s : Scope} {b : Source.Binding} {k : Kind}

def Split.rhs {count} (a : Split s b k count) (r : Row) :=
  Elaboration.curry a.args (Elaboration.annotate b.annotation r.2)

structure Plan (v : Elaboration.Frame) (s : Scope) (b : Source.Binding) where
  kind : Kind
  param : String
  spec : s.pending.lookup (Source.name b) = some ⟨[param], kind.type⟩
  fresh : v.lookup (s.key (Source.name b)) = none
  visible : s.visible.values.lookup (Source.name b) = some (s.key (Source.name b))
  split : Split s b kind
  arms : Arms v.frag kind

namespace Plan
variable {v : Elaboration.Frame} (o : Plan v s b)

def base (i : Fin o.kind.offset) : DeclPremise v.frag :=
  ⟨s.visible, [o.param], [Source.name b], one o.kind.type,
    (o.split.rhs (o.split.base i)).val, o.kind.type, o.arms.base i⟩

def step : DeclPremise v.frag :=
  ⟨s.visible, [o.param], [Source.name b, o.split.pred], (one .nat).push o.kind.type,
    (o.split.rhs o.split.step).val, o.kind.type, o.arms.step⟩

def premises : List (DeclPremise v.frag) := List.ofFn o.base ++ [o.step]

def names (key : Elaboration.Key) : Option (Elaboration.Entry (Spine.decl o.kind.type)) :=
  if key = s.key (Source.name b) then some ⟨_, .fresh⟩ else none

theorem named {x u} (h : o.names x = some u) : x = s.key (Source.name b) := by
  unfold names at h; split at h <;> simp_all

def output (v' : @Model v.types (Spine.decl o.kind.type)) : Elaboration.Frame :=
  Source.batch v o.names v'

/-- Independent of template recognition. For every type assignment
the original arms must compute the indicated unfolding at every oracle. -/
def Admitted (after : Elaboration.Frame) : Prop :=
  letI := v.types
  ∃ p : Program v.frag o.kind, p.Validates v.runtime o.arms ∧ after = o.output (p.table v.runtime)

end Plan

structure Origin (w : World) (s : Scope) (b : Source.Binding) extends Plan w.frame s b where
  checked : ∀ c ∈ toPlan.premises, DeclPremise.Lowered (w := w) c

def Step (t : Surface.Target) (v : Elaboration.Frame) (s : Scope) (d : Surface.Decl) (p : Publication)
    (after : Elaboration.Frame) (cs : List (DeclPremise v.frag)) : Prop :=
  ∃ (ts : Surface.Targets) (b : Source.Binding) (o : Plan v s b),
    d.val = .value (.recursive ts [b]) ∧ Elaboration.selected t ts = true ∧
    p = {values := [Source.name b]} ∧ cs = o.premises ∧ o.Admitted after

def Declares (t : Surface.Target) (w : World) (s : Scope) (d : Surface.Decl) (p : Publication)
    (after : Elaboration.Frame) : Prop :=
  ∃ (ts : Surface.Targets) (b : Source.Binding) (o : Origin w s b),
    d.val = .value (.recursive ts [b]) ∧ Elaboration.selected t ts = true ∧
    p = {values := [Source.name b]} ∧ o.Admitted after

end Silmaril.Logic.Lem.Recursion.NatMatch
