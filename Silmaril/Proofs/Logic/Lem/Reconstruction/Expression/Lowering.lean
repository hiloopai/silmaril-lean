module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Lowering
import Silmaril.Logic.Lem.Core.Library.Thms

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
open Core Elaboration
variable {ps ls : List String} {w : World} {ns : Namespace} {X : Forms ps}
    {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}
    {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}

theorem lowers (t : Tree w.lookup ns ps X ls Γ e a)
    (h : Licensed w ns code ok) (m : t.Meets code ok) :
    Lowers w ns ps ls Γ e a (t.emit code).erase := by
  induction t with
  | form op cs ih => exact h op _ m.1 (fun i => ih i (m.2 i))
  | var free atIndex => exact .var free atIndex
  | global r free res found => exact .global r free res found
  | bool => exact .bool
  | paren _ ih => exact .paren (ih m)
  | block _ ih => exact .block (ih m)
  | typed ann _ ih => exact .typed ann (ih m)
  | binop _ ih => exact .binop (ih m)
  | cons _ ih => exact .cons (ih m)
  | lam d ann _ ih => exact .lam d ann (ih m)
  | app _ _ i j => exact .app (i m.1) (j m.2)
  | letIn eq _ _ i j => exact .letIn eq (i m.1) (j m.2)
  | ite _ _ _ i j k => exact .ite (i m.1) (j m.2.1) (k m.2.2)
  | pair _ _ i j => exact .pair (i m.1) (j m.2)
  | tuple _ _ i j => exact .tuple (i m.1) (j m.2)
  | nil => exact .nil
  | list _ _ i j => exact .list (i m.1) (j m.2)

theorem eval_emit [TypeModel] {M : Model w.frag} {δ : TyEnv ps.length}
    {meaning : Handler X (Site.Value δ)} (data : M.reduct w.data = Data.model)
    (lists : M.reduct w.lists = Lists.model) (ext : Realizes M δ code ok meaning)
    (t : Tree w.lookup ns ps X ls Γ e a) (m : t.Meets code ok) :
    (t.emit code).eval M δ = t.denote M δ meaning := by
  induction t with
  | form op cs ih =>
    exact (ext op _ m.1).trans (congrArg (meaning op) (funext fun i => ih i (m.2 i)))
  | var | global | bool => rfl
  | paren _ ih | block _ ih | typed _ _ ih | binop _ ih | cons _ ih => exact ih m
  | lam _ _ _ ih =>
    funext ρ x
    exact congrFun (ih m) (ρ.push x)
  | letIn _ _ _ i j =>
    funext ρ
    simp only [Tree.emit, Term.letIn, Term.eval, Tree.denote, i m.1, j m.2]
  | app _ _ i j =>
    funext ρ
    simp only [Tree.emit, Term.eval, Tree.denote, i m.1, j m.2]
  | ite _ _ _ i j k =>
    funext ρ
    simp only [Tree.emit, Term.eval, Tree.denote, i m.1, j m.2.1, k m.2.2,
      Term.eval_map, data]
    rfl
  | pair _ _ i j | tuple _ _ i j =>
    funext ρ
    simp only [Tree.emit, Term.eval, Tree.denote, i m.1, j m.2, Term.eval_map, data]
    rfl
  | nil =>
    funext ρ
    simp only [Tree.emit, Tree.denote, Term.eval_map, lists]
    rfl
  | list _ _ i j =>
    funext ρ
    simp only [Tree.emit, Term.eval, Tree.denote, i m.1, j m.2, Term.eval_map, lists]
    rfl

theorem ordinary_meets (t : Tree w.lookup ns ps (ordinary ps) ls Γ e a)
    (ok : Condition (ordinary ps) w.frag) : t.Meets noForms ok := by
  induction t with
  | form op => exact nomatch op
  | _ => simp_all only [Tree.Meets, and_self]

end Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
