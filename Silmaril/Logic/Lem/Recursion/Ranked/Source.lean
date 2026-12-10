module

public import Silmaril.Logic.Lem.Recursion.Ranked.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Clause
public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs

/-! # Source correspondence for a ranked, curried tail call -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked
open Core Indreln.Binders
open Elaboration (World Scope Publication DeclPremise)
open Directives.Inline (shift)

structure Split (s : Scope) (b : Source.Binding) where
  x : Surface.Name
  y : Surface.Name
  test : Surface.Expr
  base : Surface.Expr
  key : Surface.Expr
  update : Surface.Expr
  args : ∃ f p q, b.head = .function f [p, q] ∧ Elaboration.simple p = some (x, none) ∧
    Elaboration.simple q = some (y, none)
  distinct : [Source.name b, x.val, y.val].Nodup
  binders : s.visible.constructorAt [x.val] = none ∧ s.visible.constructorAt [y.val] = none
  shape : ∃ no h fn ref, b.body.val = .ite test base no ∧ no.val = .app h update ∧
    h.val = .app fn key ∧ fn.val = .ident ⟨ref, []⟩ ∧ ref.val = Source.name b
  annotation : b.annotation = none

structure Plan (v : Elaboration.Frame) (s : Scope) (b : Source.Binding) where
  input : Ty 0
  acc : Ty 0
  out : Ty 0
  spec : s.pending.lookup (Source.name b) = some ⟨[], .arr input (.arr acc out)⟩
  fresh : v.lookup (s.key (Source.name b)) = none
  visible : s.visible.values.lookup (Source.name b) = some (s.key (Source.name b))
  split : Split s b
  arms : Arms v.frag input acc out

variable {w : World} {s : Scope} {b : Source.Binding}

namespace Plan
variable {v : Elaboration.Frame} (p : Plan v s b)

abbrev signature := sig p.input p.acc p.out

def names (k : Elaboration.Key) : Option (Elaboration.Entry p.signature.fragment) :=
  if k = s.key (Source.name b) then some ⟨_, .fn 0⟩ else none

theorem named {k u} (h : p.names k = some u) : k = s.key (Source.name b) := by
  unfold names at h; split at h <;> simp_all

def premise {a : Ty 0} (e : Surface.Expr) (t : Term v.frag (params p.input p.acc) a) :
    DeclPremise v.frag :=
  ⟨s.visible, [], [p.split.y.val, p.split.x.val], params p.input p.acc, e.val, a, t⟩

/-- All four expressions are checked with both parameters in scope.
The weakening of the test and key rules out hidden accumulator uses. -/
def premises : List (DeclPremise v.frag) :=
  let r := shift (one p.input) p.acc
  [p.premise p.split.test (rename r p.arms.stop), p.premise p.split.base p.arms.result,
   p.premise p.split.key (rename r p.arms.next), p.premise p.split.update p.arms.update]

def output (N : @Model v.types (v.frag.sum p.signature.fragment)) : Elaboration.Frame :=
  let pr : World := {
    frag := v.frag, data := v.data, lists := v.lists, lookup := v.lookup
    types := v.types, runtime := v.runtime, bodyAt := v.bodyAt, families := v.families
    model := fun [_] ty _ δ => (ty.body.denote δ).point }
  letI := v.types
  let after := pr.batch p.names (N.reduct Hom.right) (fun [_] ty _ δ => (ty.body.denote δ).point)
  {after.frame with Note := v.Note, notes := v.notes}

end Plan

structure Origin (w : World) (s : Scope) (b : Source.Binding) extends Plan w.frame s b where
  checked : ∀ c ∈ toPlan.premises, DeclPremise.Lowered (w := w) c

/-- The independent rule requests the least total expansion. A manual
certificate may use a different order from the executable checker. -/
def Admitted {v : Elaboration.Frame} (p : Plan v s b) (after : Elaboration.Frame) : Prop :=
  letI := v.types
  ∃ total : ∀ δ, p.arms.group.Total v.runtime δ, after = p.output (p.arms.group.extend v.runtime total)

def Step (t : Surface.Target) (v : Elaboration.Frame) (s : Scope) (d : Surface.Decl) (p : Publication)
    (after : Elaboration.Frame) (cs : List (DeclPremise v.frag)) : Prop :=
  match d.val with
  | .value (.recursive ts bs) =>
    ∃ (b : Source.Binding) (o : Plan v s b), bs = [b] ∧ Elaboration.selected t ts = true ∧
      p = {values := [Source.name b]} ∧ cs = o.premises ∧ Admitted o after
  | _ => False

def Declares (t : Surface.Target) (w : World) (s : Scope) (d : Surface.Decl) (p : Publication)
    (after : Elaboration.Frame) : Prop :=
  ∃ (ts : Surface.Targets) (b : Source.Binding) (o : Origin w s b),
    d.val = .value (.recursive ts [b]) ∧ Elaboration.selected t ts = true ∧
    p = {values := [Source.name b]} ∧ Admitted o.toPlan after

end Silmaril.Logic.Lem.Recursion.Ranked
