module

public import Silmaril.Logic.Lem.Recursion.Iteration.Check
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Check
public import Silmaril.Logic.Lem.Recursion.NatMatch.Elaborate

/-! # Source rules for qualified iteration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration
open Core
open Elaboration (Scope World DeclPremise Publication)
open Spine.Ordered.Qualified (Slot)
variable {v : Elaboration.Frame} {s : Scope} {b : Source.Binding} {ps : List String} {a d : Ty ps.length}

/-- The literal zero and disjoint offset one on the first of three
arguments use the common nat match rule. The other form keeps the
entire curried body. -/
inductive Rows (s : Scope) (b : Source.Binding) : Kind → Type where
  | bounded (split : NatMatch.Split s b .repeat 3) : Rows s b .bounded
  | unbounded (rhs : Surface.Expr) (original : ∃ f, Elaboration.bindingRhs b = some (f, rhs)) :
      Rows s b .unbounded

def Rows.premises (name : String) : {k : Kind} → Rows s b k → Arms v.frag d a k → List (DeclPremise v.frag)
  | _, .bounded p, .bounded z c =>
    [⟨s.visible, ps, [name, Source.name b], _, (p.rhs (p.base ⟨0, by decide⟩)).val, _, z⟩,
     ⟨s.visible, ps, [name, Source.name b, p.pred], _, (p.rhs p.step).val, _, c⟩]
  | _, .unbounded e _, .unbounded u => [⟨s.visible, ps, [name, Source.name b], _, e.val, _, u⟩]

structure Plan (v : Elaboration.Frame) (s : Scope) (b : Source.Binding) where
  ps : List String
  kind : Kind
  state : Ty ps.length
  slot : Slot v s b ps (kind.type state)
  spec : s.pending.lookup (Source.name b) = some ⟨ps, slot.type⟩
  fresh : v.lookup (s.key (Source.name b)) = none
  visible : s.visible.values.lookup (Source.name b) = some (s.key (Source.name b))
  rows : Rows s b kind
  arms : Arms v.frag slot.dict state kind

namespace Plan
variable (o : Plan v s b)

def premises := o.rows.premises (v := v) o.slot.name o.arms

def names (key : Elaboration.Key) : Option (Elaboration.Entry (Spine.decl o.slot.type)) :=
  if key = s.key (Source.name b) then some ⟨_, .fresh⟩ else none

theorem named {x u} (h : o.names x = some u) : x = s.key (Source.name b) := by
  unfold names at h; split at h <;> simp_all

def output (T : @Model v.types (Spine.decl o.slot.type)) : Elaboration.Frame :=
  { Source.batch v o.names T with notes := o.slot.mark :: v.notes }

def Admitted (after : Elaboration.Frame) : Prop :=
  letI := v.types
  ∃ (p : Kernel v.frag o.slot.dict o.state) (q : o.kind.Supply),
    Certified v.data o.arms p ∧ after = o.output (p.table v.runtime q)

end Plan

def Step (t : Surface.Target) (v : Elaboration.Frame) (s : Scope) (d : Surface.Decl) (p : Publication)
    (after : Elaboration.Frame) (cs : List (DeclPremise v.frag)) : Prop :=
  ∃ ts b, ∃ o : Plan v s b, d.val = .value (.recursive ts [b]) ∧ Elaboration.selected t ts = true ∧
    p = {values := [Source.name b]} ∧ cs = o.premises ∧ o.Admitted after

def Declares (t : Surface.Target) (w : World) (s : Scope) (d : Surface.Decl) (p : Publication)
    (after : Elaboration.Frame) : Prop :=
  ∃ cs, Step t w.frame s d p after cs ∧ ∀ c ∈ cs, c.Lowered (w := w)

end Silmaril.Logic.Lem.Recursion.Iteration
