module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Clause

/-! # References in the private simultaneous scope of a recursive declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written
open Core Reconstruction.Expression
open Elaboration (Namespace World Scope)

variable {ps : List String} {w : World} {env : Scope} {bs : List Binding} (h : Header w env bs ps)

/-- A recursive body uses precisely this declaration table. Lookups
either select a fresh slot or inject an earlier symbol. Annotations
and lambda domains also retain the table's lexical scope. -/
inductive Scoped (h : Header w env bs ps) : Forms ps where
  | ref {ls Γ p k} (r : Ref (w.frag.sum h.sig.fragment) ps.length) :
      ls.finIdxOf? p.root.val = none → env.visible.Resolves (Elaboration.components p) k →
      h.declarations.lookup k = some ⟨r.scheme, r.sym⟩ → Scoped h ⟨ls, Γ, .ident p, r.type⟩ Fin.elim0
  | typed {ls Γ e t a} : Elaboration.Annotation.Fits env.visible ps t a →
      Scoped h ⟨ls, Γ, .typed e t, a⟩ (fun _ : Fin 1 => ⟨ls, Γ, e.val, a⟩)
  | lam {ls Γ p rest x e a b} : Elaboration.distinct (p :: rest) → Elaboration.DomainIn env.visible ps p x a →
      Scoped h ⟨ls, Γ, .lambda (p :: rest) e, .arr a b⟩
        (fun _ : Fin 1 => ⟨x :: ls, Γ.push a, (Elaboration.curry rest e).val, b⟩)

variable {h}

def Scoped.meaning {I : TypeModel} (N : Model (w.frag.sum h.sig.fragment)) (δ : TyEnv ps.length) :
    Handler (Scoped h) (Site.Value δ)
  | _, _, _, .ref r .., _, _ => r.eval N δ
  | _, _, _, .typed _, cs, ρ => cs 0 ρ
  | _, _, _, .lam .., cs, ρ => fun x => cs 0 (ρ.push x)

def Scoped.code : Handler (Scoped h) (Site.Code h.declarations.frag)
  | _, _, _, .ref r .., _ => .global r
  | _, _, _, .typed _, cs => cs 0
  | _, _, _, .lam .., cs => .lam (cs 0)

theorem Scoped.licensed : Licensed h.declarations env.visible (Scoped.code (h := h)) (fun _ _ => True) := by
  intro q n qs tag cs _ sub
  cases tag <;> first | exact .global _ ‹_› ‹_› ‹_› | exact .typed ‹_› (sub 0) | exact .lam ‹_› ‹_› (sub 0)

theorem Scoped.realizes {I : TypeModel} (N : Model (w.frag.sum h.sig.fragment)) (δ : TyEnv ps.length) :
    Realizes (ps := ps) N δ (Scoped.code (h := h)) (fun _ _ => True) (Scoped.meaning N δ) := by
  intro q n qs tag cs _; cases tag <;> rfl

variable {X : Forms ps} {ns : Namespace}

/-- Move the simultaneous names out of the ambient global table.
All other extension nodes keep their ordered child contexts. -/
def enclose {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length} :
    Tree h.declarations.lookup env.visible ps X ls Γ e a →
    Tree w.lookup ns ps (Forms.sum (Scoped h) X) ls Γ e a
  | .global r localFree res found => .form (.inl (.ref r localFree res found)) (fun i => i.elim0)
  | .typed ann t => .form (.inl (.typed ann)) (fun _ => enclose t)
  | .lam d p b => .form (.inl (.lam d p)) (fun _ => enclose b)
  | .form op cs => .form (.inr op) (fun i => enclose (cs i))
  | .var rest ix => .var rest ix
  | .bool => .bool
  | .paren t => .paren (enclose t)
  | .block t => .block (enclose t)
  | .binop t => .binop (enclose t)
  | .cons t => .cons (enclose t)
  | .app f x => .app (enclose f) (enclose x)
  | .letIn eq u b => .letIn eq (enclose u) (enclose b)
  | .ite c t f => .ite (enclose c) (enclose t) (enclose f)
  | .pair l r => .pair (enclose l) (enclose r)
  | .tuple l r => .tuple (enclose l) (enclose r)
  | .nil => .nil
  | .list x xs => .list (enclose x) (enclose xs)

end Silmaril.Logic.Lem.Recursion.Source.Written
