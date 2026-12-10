module

public import Silmaril.Logic.Lem.Recursion.Spine.Lowering
public import Silmaril.Logic.Lem.Recursion.Source.Clause
public import Silmaril.Logic.Lem.Elaboration.Expression.Check

/-! # Source rules for a curried function matching one list parameter -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine

open Core
open Elaboration (World Scope Publication)

def declarations (w : World) (k : Elaboration.Key) (sig : Elaboration.Signature) : World :=
  Source.Header.provisional w (decl sig.result) fun x =>
    if x = k then some ⟨sig.scheme, .inr .fresh⟩ else (w.lookup x).map (Elaboration.Entry.map Hom.left)

def binder (p : Surface.Pattern) : Option String :=
  (Elaboration.simple p).map (·.1.val)

/-- Exactly two disjoint list patterns. Parameter names are disjoint
from pattern binders, so abstracting the parameters inside either
arm preserves lexical scope. -/
structure Split (ns : Elaboration.Namespace) (b : Source.Binding) (ix : Nat) where
  args : List Surface.Pattern
  hd : String
  tl : String
  base : Surface.Expr
  step : Surface.Expr
  head : ∃ x, b.head = .function x args
  shape : ∃ e x z c h t y ys,
    b.body.val = .cases (some e) [(z, base), (c, step)] ∧
    e.val = .ident ⟨x, []⟩ ∧ args[ix]?.bind binder = some x.val ∧
    z.val = .list [] ∧ c.val = .cons h t ∧
    Elaboration.simple h = some (y, none) ∧ Elaboration.simple t = some (ys, none) ∧
    y.val = hd ∧ ys.val = tl
  distinct : (tl :: hd :: args.filterMap binder).Nodup
  binders : ∀ x ∈ tl :: hd :: args.filterMap binder, ns.constructorAt [x] = none

variable {w : World} {s : Scope} {b : Source.Binding}

def Split.rhs {ns ix} (d : Split ns b ix) (e : Surface.Expr) : Surface.Expr :=
  Elaboration.curry d.args (Elaboration.annotate b.annotation e)

/-- Both original arms are typed in the preceding namespace augmented
only with the function's own pending signature. -/
structure Origin (w : World) (s : Scope) (b : Source.Binding) where
  sig : Elaboration.Signature
  spec : s.pending.lookup (Source.name b) = some sig
  fresh : w.lookup (s.key (Source.name b)) = none
  visible : s.visible.values.lookup (Source.name b) = some (s.key (Source.name b))
  elt : Ty sig.params.length
  arms : Arms w.frag elt sig.result
  split : Split s.visible b arms.pos.index
  nil : Elaboration.Lowers (declarations w (s.key (Source.name b)) sig) s.visible sig.params
    [] Fin.elim0 (split.rhs split.base).val sig.result arms.nil.erase
  cons : Elaboration.Lowers (declarations w (s.key (Source.name b)) sig) s.visible sig.params
    [split.tl, split.hd] (stepCtx elt) (split.rhs split.step).val sig.result arms.cons.erase

def Origin.world (o : Origin w s b) (u : Elaboration.Body w.frag o.sig.scheme) :=
  w.extend (s.key (Source.name b)) o.sig.scheme u

/-- Semantic installation rule. The inductive use rule certifies every
recursive reference. No success premise about the checker occurs here. -/
def Declares (t : Surface.Target) (before : Elaboration.Frame) (s : Scope)
    (d : Surface.Decl) (p : Publication) (after : Elaboration.Frame) : Prop :=
  ∃ (w : World) (ts : Surface.Targets) (b : Source.Binding) (o : Origin w s b)
    (u : Elaboration.Body w.frag o.sig.scheme), w.frame = before ∧
    d.val = .value (.recursive ts [b]) ∧ Elaboration.selected t ts = true ∧
    p = {values := [Source.name b]} ∧ Nonempty (Compiled o.arms) ∧ o.arms.Implements w.data w.lists u ∧
    after = (o.world u).frame

end Silmaril.Logic.Lem.Recursion.Spine
