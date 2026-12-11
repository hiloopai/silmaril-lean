module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Renaming

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
open Core Elaboration Indreln.Binders
variable {ps ls : List String} {Γ : Ctx ps.length ls.length} {S : String → Prop}
    {F : Fragment} {get : Lookup F} {ns : Namespace} {X : Forms ps} {e : Surface.ExprNode} {a : Ty ps.length}
    {D : TypeModel} (M : Model F) (δ : TyEnv ps.length) (ext : Handler X (Site.Value δ))

private theorem evalVar {path : Surface.Path} {i} (loc : path.rest = [])
    (found : ls.finIdxOf? path.root.val = some i) (eq : Γ i = a) (ρ : Env δ Γ) :
    let v : Tree get ns ps X ls Γ (.ident path) a := eq ▸ Tree.var loc found
    v.denote M δ ext ρ = (eq ▸ ρ i) := by cases eq; rfl

private theorem push (r : Move ls Γ) (name : String) (ρ : Env δ r.ctx) (x : Val δ a) :
    (r.push name a).ren.pull (ρ.push x) = (r.ren.pull ρ).push x := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem plain_eval (t : Tree get ns ps X ls Γ e a) (h : t.UsesOnly S)
    (r : Move ls Γ) (p : t.Plan r) (ρ : Env δ r.ctx) :
    (t.move r p).denote M δ ext ρ = t.denote M δ ext (r.ren.pull ρ) := by
  induction t generalizing S with
  | form => exact h.elim
  | @var ls Γ path i free found => exact evalVar M δ ext free _ (r.ren i).2 ρ
  | bool | global | nil => rfl
  | paren _ i | block _ i | typed _ _ i | binop _ i | cons _ i => exact i h r p ρ
  | lam _ _ _ i =>
    funext x
    exact (i h _ p (ρ.push x)).trans (congrArg _ (push δ r _ ρ x))
  | letIn _ u b i j =>
    have x := i h.1 r p.1 ρ
    have y := j h.2 _ p.2 (ρ.push ((u.move r p.1).denote M δ ext ρ))
    exact y.trans (congrArg (b.denote M δ ext) ((push δ r _ ρ _).trans (congrArg _ x)))
  | app _ _ i j => exact congr (i h.1 r p.1 ρ) (j h.2 r p.2 ρ)
  | pair _ _ i j | tuple _ _ i j => exact congrArg₂ Prod.mk (i h.1 r p.1 ρ) (j h.2 r p.2 ρ)
  | list _ _ i j => exact congrArg₂ List.cons (i h.1 r p.1 ρ) (j h.2 r p.2 ρ)
  | ite _ _ _ i j k =>
    simp only [Tree.move, Tree.denote, j h.2.1 r p.2.1 ρ, k h.2.2 r p.2.2 ρ]
    rw [i h.1 r p.1 ρ]

end Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
