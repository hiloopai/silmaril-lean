module

public import Silmaril.Logic.Lem.Recursion.Source.Clause
public import Silmaril.Logic.Lem.Pattern.Primitives.Thms

/-! # Matching the original argument of a recursive list function -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Source

open Core Directives

variable {ps : List String} {w : Elaboration.World} {s : Elaboration.Scope} {bs : List Binding}
  {h : Header w s bs ps} {src : Binding} {a b : Ty ps.length}

/-- The input variable remains in scope, even in the nil arm. -/
abbrev stepCtx {n : Nat} (a : Ty n) := ((one (.list a)).push a).push (.list a)

/-- One argument, matched immediately by the two disjoint list arms.
Each checked expression retains its lexical environment. -/
structure Cases (h : Header w s bs ps) (src : Binding) (a b : Ty ps.length) where
  param : String
  hd : String
  tl : String
  base : Surface.Expr
  step : Surface.Expr
  parameter : ∃ n p, src.head = .function n [p] ∧ Elaboration.DomainIn s.visible ps p param (.list a)
  annotation : ∀ t ∈ src.annotation, Elaboration.TypeIn s.visible ps t.val b
  binders : ∀ x ∈ [param, hd, tl], s.visible.constructorAt [x] = none
  distinct : hd ≠ tl
  consFirst : Bool
  shape : ∃ e x z c, src.body.val = .cases (some e)
    (if consFirst then [(c, step), (z, base)] else [(z, base), (c, step)]) ∧
    e.val = .ident ⟨x, []⟩ ∧ x.val = param ∧
    Pattern.Reads s.visible z.val (.nil (a := a)) ∧ Pattern.Reads s.visible c.val (.cons (a := a) hd tl)
  nil : Expression h [param] (one (.list a)) base.val b
  cons : Expression h [tl, hd, param] (stepCtx a) step.val b

namespace Cases

def nilSub {n : Nat} (w : Elaboration.World) (a : Ty n) : Inline.Sub w.frag (one (.list a)) Fin.elim0 :=
  Fin.cases ((Lists.nil a).map w.lists) fun i => i.elim0

def consSub {n : Nat} (w : Elaboration.World) (a : Ty n) :
    Inline.Sub w.frag (stepCtx a) ((one a).push (.list a)) :=
  Fin.cases (.var 0) (Fin.cases (.var 1)
    (Fin.cases (.app (.app ((Lists.cons a).map w.lists) (.var 1)) (.var 0)) (fun i => i.elim0)))

variable (c : Cases h src a b)

def rules : Rules w.frag h.sig (.list a) b :=
  .list (c.nil.body.subst (nilSub w a)) (c.cons.body.subst (consSub w a))

variable {I : TypeModel} (M : Model (w.frag.sum h.sig.fragment)) (δ : TyEnv ps.length)

/-- Direct semantics of the original arms, before substitution and
termination checking. The step puts the tail at index zero. -/
def value : List (Val δ a) → Val δ b
  | [] => c.nil.rhs.term.eval M δ ((emptyEnv δ).push [])
  | x :: xs => c.cons.rhs.term.eval M δ ((((emptyEnv δ).push (a := .list a) (x :: xs)).push x).push xs)

open Silmaril.Logic.Lem.Pattern (Pat Includes Observations)

variable [Observations] (st : (M.reduct Hom.left).reduct w.data = Data.model)

/-- Give the common pattern library its observer primitives on the right.
The original arm bodies on the left do not inspect this copy. -/
def matrix :
    List (Lem.Pattern.Clause (M.sum Lem.Pattern.Primitives.model) [(c.param, .list a)] (.list a) b) :=
  let D : Includes (M.sum Lem.Pattern.Primitives.model) Data.model := ⟨(w.data.comp Hom.left).comp Hom.left, st⟩
  let P : Includes (M.sum Lem.Pattern.Primitives.model) Lem.Pattern.Primitives.model := ⟨Hom.right, rfl⟩
  let Row := Lem.Pattern.Clause (M.sum Lem.Pattern.Primitives.model) [(c.param, .list a)] (.list a) b
  let z : Row := ⟨.via (.nil P a) .wild, by exact List.nodup_nil, c.nil.rhs.term.map Hom.left⟩
  let r : Row := ⟨Pat.cons D P (.bind c.hd) (.bind c.tl), by
      change [c.tl, c.hd].Nodup
      simp [c.distinct.symm], c.cons.rhs.term.map Hom.left⟩
  if c.consFirst then [r, z] else [z, r]

/-- Index in the original match, before reducing to the disjoint list rules. -/
def index (xs : List (Val δ a)) : Nat := if xs.isEmpty == c.consFirst then 1 else 0

end Cases

def Cases.input {n : Nat} {a d : Ty n} (e : .list a = d) {I : TypeModel} (δ : TyEnv n) (xs : List (Val δ a)) :
    Val δ d :=
  e ▸ xs

/-- All clauses for one member. Direct constructor equations are
disjoint and can also occur in reverse order. -/
def Rows (h : Header w s bs ps) (sources : List Binding) (rs : Rules w.frag h.sig a b) : Prop :=
  (List.Forall₂ (Corresponds h) sources rs.clauses ∨ List.Forall₂ (Corresponds h) sources.reverse rs.clauses) ∨
    ∃ (src : Binding) (u : Ty ps.length) (e : .list u = a) (c : Cases h src u b),
      sources = [src] ∧ rs = e ▸ c.rules

end Silmaril.Logic.Lem.Recursion.Source
