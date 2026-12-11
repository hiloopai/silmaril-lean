module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Adapter
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Read

/-! # Original operands and both frames of a curried installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual.Written
open Core Elaboration Reconstruction
open Source.Written (decl position body_at)
open Spine.Clauses.Written (Operand)
open Recursion.Clauses.Written (context)
variable {w v : World} {t : Surface.Target} {s : Scope} {bs : List Source.Binding}
  {span : Surface.Span} {ts : Surface.Targets}

inductive At (o : Origin w s t bs) : Source.Binding → Type where
  | base (i) : At o (o.pair i).z
  | step (i) : At o (o.pair i).c

def At.operand {o : Origin w s t bs} : {b : Source.Binding} → At o b → Operand o.lex s o.ps b.body.val
  | _, .base i => Operand.peel _ _ _ (.root (o.base i))
  | _, .step i => Operand.peel _ _ _ (.root (o.step i))

structure Reading (t : Surface.Target) (w v : World) (s : Scope) (bs : List Source.Binding) where
  before : World
  prior : w.frame = before.frame
  group : Origin before s t bs
  output : v.frame = (before.install group.batch).frame
  job : (i : Fin bs.length) → At group (bs.get i)

variable (g : Reading t w v s bs)
namespace Reading

def plan : Whole.Plan (Source.Written.decl span ts bs) := fun i =>
  .single (Recursion.Clauses.Written.context (g.job (position i)).operand.body)

def trees : (g.plan (span := span) (ts := ts)).Trees w s := fun i _ =>
  let z := (g.job (position i)).operand.body
  let move (q : Elaboration.Frame) := Expression.Tree q.lookup s.visible g.group.ps
    (g.group.lex.forms s g.group.ps) z.locals z.ctx (bs.get (position i)).body.val z.type
  let root : move w.frame := Eq.mp (congrArg move g.prior.symm) z.tree
  Eq.mp (congrArg (fun b : Surface.Expr => (Recursion.Clauses.Written.context z).Tree w s.visible b.val) (body_at i).symm) root

end Reading

inductive Contract (t : Surface.Target) : Whole.Contract where
  | group {w v : World} (f : Extension w v) {s bs span ts}
      (g : Reading t w v s bs) (ok : selected t ts) :
      Contract t f s (Source.Written.decl span ts bs) {values := names bs} g.plan

def Reading.installation (f : Extension w v) (ok : selected t ts) :
    Whole.Installation (Contract t) f s (Source.Written.decl span ts bs) {values := names bs} :=
  ⟨g.plan, .group f g ok, g.trees⟩

/-- The candidate together with the predecessor must be the *actual*
assignment of the issued extension. Both sets of equations characterize it. -/
def Reading.Describes (N : Interpretation v.frag) : Prop :=
  letI := g.before.types
  let o := g.group
  ∀ Y : Model o.S.fragment,
    (o.Equations g.before.runtime (o.lex.meaning s o.ps) Y ↔ HEq N.terms (g.before.runtime.sum Y)) ∧
    (o.targets g.before.runtime Y ↔ HEq N.terms (g.before.runtime.sum Y))

inductive Aligned (t : Surface.Target) {w v : World} {f : Extension w v} {s : Scope} (N : Interpretation v.frag) :
    {d : Surface.Decl} → {pub : Publication} → Whole.Installation (Contract t) f s d pub → Prop where
  | group {bs : List Source.Binding} {span : Surface.Span} {ts : Surface.Targets} (g : Reading t w v s bs) (ok : selected t ts) :
      N.reduct f.hom = Development.runtime w → g.Describes N → Aligned t N (g.installation (span := span) f ok)

def meaning (t : Surface.Target) : Standard.Denotation.Whole.Meaning (Contract t) := fun x N => Aligned t N x

end Silmaril.Logic.Lem.Recursion.Spine.Mutual.Written
