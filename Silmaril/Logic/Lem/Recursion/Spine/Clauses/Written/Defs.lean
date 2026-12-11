module

public import Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Children
public import Silmaril.Logic.Lem.Recursion.Clauses.Written.Scope
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Clauses.Written.Children

/-! # Right-hand sides of joined list clauses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written
open Core Elaboration Reconstruction Reconstruction.Expression
open Recursion.Clauses.Written (Lexicon Entry)
variable {ps : List String} {w v : World} {s : Scope} {t : Surface.Target} {e : Extension w v}
    {bs : List Source.Binding} {b : Source.Binding} {ix : Nat} {loc : Surface.Span} {ts : Surface.Targets}

theorem exposes (l : Lexicon w t) : ExposesRows (l.forms s ps) :=
  Proofs.exposes l

structure Operand (l : Lexicon w t) (s : Scope) (ps : List String) (e : Surface.ExprNode) where
  body : Binding.Body w.lookup s.visible (l.forms s ps) e
  ready : body.tree.Meets (l.code s ps) (l.ready s ps)

namespace Operand
variable {l : Lexicon w t} {ls : List String} {Γ : Ctx ps.length ls.length} {a : Ty ps.length}
  {e : Surface.ExprNode} {u : Term w.frag Γ a}

theorem lowers (x : Operand l s ps e) :
    Lowers w s.visible ps x.body.locals x.body.ctx e x.body.type (x.body.tree.emit (l.code s ps)).erase :=
  x.body.tree.lowers (l.licensed s ps) x.ready

def root (r : l.Result s ps ls Γ e u) : Operand l s ps e := ⟨⟨ls, Γ, a, r.tree⟩, r.meets⟩

def peel (pats : List Surface.Pattern) (a : Option Surface.Ty) (b : Surface.Expr)
    (x : Operand l s ps (curry pats (annotate a b)).val) : Operand l s ps b.val :=
  let h : Binding.Exposes (l.forms s ps) := l.exposes s ps
  let y := Binding.parameters h (Binding.annotated h (Binding.start b) a) pats x.body.tree
  ⟨y.body, y.under.meets x.ready⟩

def casesBody {rs : List Row} : Operand l s ps (.cases none rs) →
    (i : Fin rs.length) → Operand l s ps (rs.get i).2.val
  | ⟨⟨_, _, _, .form tag cs⟩, ok⟩, i =>
    let eq := exposes l tag
    let j := i.cast eq.1
    eq.2 _ i ▸ (⟨⟨_, _, _, cs j⟩, ok.2 j⟩ : Operand l s ps _)

/-- A simple head is abstracted by a single lambda. Every other
head matrix must expose exactly the original ordered row children. -/
def heads (i : Surface.Span) (rs : List Row) :
    Operand l s ps ((headLambda? s.visible rs).getD ⟨i, .cases none rs⟩).val →
    (j : Fin rs.length) → Operand l s ps (rs.get j).2.val :=
  match rs with
  | [] => fun _ j => j.elim0
  | [(p, e)] =>
      if h : Lem.Pattern.Linker.needsPattern s.visible p then
        fun z j => casesBody (by simpa [headLambda?, h] using z) j
      else
        fun z j =>
          have x : Operand l s ps (curry [p] e).val := by simpa [headLambda?, h] using z
          (Fin.eq_zero j).symm ▸ (peel [p] none e x)
  | _ :: _ :: _ => casesBody

end Operand

/-- The nil position is witnessed on the original patterns as well as
the bodies, including when two right-hand sides are equal. -/
def Order (d : Split s.visible b ix) (bs : List Source.Binding) (k : Nat) : Prop :=
  ∃ z pre post, k = pre.length ∧ d.rows.map ConsArm.row = pre ++ post ∧ rowPattern z.val = .list [] ∧
    ∃ tl names, Rows (Source.name b) tl names bs (pre ++ (z, d.base) :: post)

structure Reading (t : Surface.Target) (e : Extension w v) (s : Scope) (bs : List Source.Binding) where
  lex : Lexicon w t
  binding : Source.Binding
  multiple : 2 ≤ bs.length
  joined : Input bs binding
  origin : Origin w s binding
  compiled : Compiled origin.arms
  nil : lex.Result s origin.sig.params origin.nil.child.locals _ origin.nil.child.node origin.base
  cons : lex.Result s origin.sig.params origin.cons.child.locals _ origin.cons.child.node origin.step
  exported : Source.Written.Inputs.Definition (sc := origin.sig.scheme) e (s.key (Source.name binding))
    (compiled.body w.data w.lists)

namespace Reading
variable (g : Reading t e s bs)

def base : Operand g.lex s g.origin.sig.params g.origin.split.base.val :=
  Operand.peel g.origin.split.args g.binding.annotation g.origin.split.base (.root g.nil)

def arm (i : Fin g.origin.split.rows.length) :
    Operand g.lex s g.origin.sig.params (g.origin.split.rows.get i).row.2.val :=
  let d := g.origin.split
  let a := d.rows.get i
  let j := i.cast (show d.rows.length = d.heads.length from (List.length_map ..).symm)
  let args := stepArgs d.args g.origin.pos.index d.tl d.headShadows
  have eq : (d.heads.get j).2 = curry args (annotate g.binding.annotation a.row.2) := by
    simp only [j, a, args, Split.heads, List.get_eq_getElem, Fin.val_cast, List.getElem_map]
  let z := Operand.heads g.binding.body.span d.heads (.root g.cons) j
  Operand.peel args g.binding.annotation a.row.2 (congrArg (fun q : Surface.Expr => q.val) eq ▸ z)

def bodies (k : Nat) : List (Entry w s (g.lex.forms s g.origin.sig.params)) :=
  let cs : List (Entry w s (g.lex.forms s g.origin.sig.params)) :=
    List.ofFn fun i => ⟨_, (g.arm i).body⟩
  cs.take k ++ ⟨_, g.base.body⟩ :: cs.drop k

end Reading
end Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written
