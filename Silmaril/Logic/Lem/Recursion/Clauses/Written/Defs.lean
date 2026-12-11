module

public import Silmaril.Logic.Lem.Recursion.Clauses.Written.Scope

/-! # Original operands of independent and interleaved clauses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Clauses.Written
open Core Elaboration Reconstruction
open Source.Written (decl)
open Source.Written.Inputs (Definition)
variable {w v : World} {t : Surface.Target} {s : Scope} {ts : Surface.Targets} {loc : Surface.Span}
    {b : Source.Binding} {f : Extension w v}

def focus (u : Lexicon w t) {e} (b : Source.Binding) (h : rhs b = some e) :
    Expression.Binding.Peel w.lookup s.visible (u.forms s []) e b.body.val :=
  match b, h with
  | ⟨.function _ (x :: xs), ann, body⟩, eq =>
    (Option.some.inj eq) ▸ Expression.Binding.parameters (u.exposes s [])
      (Expression.Binding.annotated (u.exposes s []) (Expression.Binding.start body) ann) (x :: xs)

structure Single (t : Surface.Target) (f : Extension w v) (s : Scope) (b : Source.Binding) where
  lex : Lexicon w t
  expr : Surface.Expr
  origin : rhs b = some expr
  type : Ty 0
  free : Fresh w.frame s (Source.name b)
  clear : TupleShape.clear type
  code : Term w.frag Fin.elim0 type
  full : lex.Result s [] [Source.name b] (one type) expr.val (Spine.Ordered.weaken code)
  exported : Definition (sc := ⟨0, type⟩) f (s.key (Source.name b)) code

def Single.operand (g : Single t f s b) := focus g.lex b g.origin g.full.tree

/-- Two candidate functions share the lexical scope. Only the cons
row sees the two fields of the matched list. -/
structure Three (t : Surface.Target) (f : Extension w v) (s : Scope) where
  lex : Lexicon w t
  rows : Rows s
  a : Ty 0
  b : Ty 0
  peer : Ty 0
  free : Fresh w.frame s (Source.name rows.zero) ∧ Fresh w.frame s (Source.name rows.other)
  clear : TupleShape.clear (fn a b) ∧ TupleShape.clear peer
  group : Group w.frag a b peer
  compiled : Spine.Compiled group.arms
  zero : lex.Result s [] rows.locals _ (annotate rows.zero.annotation rows.zero.body).val group.nil
  other : lex.Result s [] rows.locals ((one (fn a b)).push peer) rows.expr.val (Spine.Ordered.weaken group.peer)
  more : lex.Result s [] (rows.locals ++ [rows.xs, rows.x]) _
    (annotate rows.more.annotation rows.more.body).val group.cons
  first : Definition (sc := ⟨0, fn a b⟩) f (s.key (Source.name rows.zero)) (compiled.body w.data w.lists)
  second : Definition (sc := ⟨0, peer⟩) f (s.key (Source.name rows.other)) group.peer

namespace Three
variable (g : Three t f s)

def base := Expression.Binding.annotated (g.lex.exposes s []) (Expression.Binding.start g.rows.zero.body)
  g.rows.zero.annotation g.zero.tree
def independent := focus g.lex g.rows.other g.rows.peer g.other.tree
def step := Expression.Binding.annotated (g.lex.exposes s []) (Expression.Binding.start g.rows.more.body)
  g.rows.more.annotation g.more.tree

theorem map_arrange {α β : Type _} (k : α → β) (p : Position) (d : Bool) (x y z : α) :
    (p.arrange d x y z).map k = p.arrange d (k x) (k y) (k z) := by
  cases p <;> cases d <;> rfl

def entries : Entries w s (g.lex.forms s []) (decl loc ts g.rows.bindings) where
  bodies := g.rows.position.arrange g.rows.consFirst
    ⟨g.rows.zero.body, g.base.body⟩ ⟨g.rows.other.body, g.independent.body⟩ ⟨g.rows.more.body, g.step.body⟩
  ordered := by
    unfold Whole.operands decl Whole.bodies Rows.bindings
    simp only [map_arrange]

end Three

open Expression
variable {ps : List String} {X : Forms ps} {d : Surface.Decl}
  {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}

private theorem transfer {x y : Surface.ExprNode} (u : Binding.Body w.lookup s.visible X x)
    (h : x = y) (ready : u.tree.Meets code ok) : (h ▸ u).tree.Meets code ok := by
  cases h
  exact ready

theorem Entries.meets (es : Entries w s X d) (i : Fin (Whole.operands d.val).length)
    (all : ∀ u ∈ es.bodies, u.2.tree.Meets code ok) : (es.body i).tree.Meets code ok := by
  unfold Entries.body
  exact transfer _ _ (all _ (List.get_mem _ _))

variable {e : Extension w v}
theorem Single.meets (g : Single t e s b) :
    g.operand.body.tree.Meets (g.lex.code s []) (g.lex.ready s []) :=
  g.operand.under.meets g.full.meets

theorem Three.meets (g : Three t e s) (i : Fin (Whole.operands (Source.Written.decl loc ts g.rows.bindings).val).length) :
    ((g.entries (loc := loc) (ts := ts)).body i).tree.Meets (g.lex.code s []) (g.lex.ready s []) :=
  Entries.meets _ i (Position.every g.rows.position g.rows.consFirst
    (g.base.under.meets g.zero.meets) (g.independent.under.meets g.other.meets) (g.step.under.meets g.more.meets))

end Silmaril.Logic.Lem.Recursion.Clauses.Written
