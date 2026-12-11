module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Scope

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Proofs
open Core Reconstruction.Expression
open Elaboration (World Scope Namespace)

variable {w : World} {env : Scope} {bs : List Binding} {h : Header w env bs} {I : TypeModel}
  {ns : Namespace} {X : Forms []} {ls : List String} {Γ : Ctx ([] : List String).length ls.length}
  {e : Surface.ExprNode} {a : Ty ([] : List String).length}

theorem denote_enclose (t : Tree h.declarations.lookup env.visible [] X ls Γ e a)
    (N : Model (w.frag.sum h.sig.fragment)) (δ : TyEnv 0) (other : Handler X (Site.Value δ)) :
    (enclose (ns := ns) t).denote (ps := []) (N.reduct Hom.left) δ (Handler.sum (Scoped.meaning N δ) other) =
      t.denote (ps := []) N δ other := by
  induction t with
  | form op _ ih => exact congrArg (other op) (funext ih)
  | ite _ _ _ i j k =>
    funext ρ
    simp only [enclose, Tree.denote, j, k]
    rw [i]
  | var | bool | nil | global => rfl
  | paren _ eq | block _ eq | binop _ eq | cons _ eq | typed _ _ eq => exact eq
  | lam _ _ _ eq => exact funext fun ρ => funext fun x => congrFun eq (ρ.push x)
  | pair _ _ l r | tuple _ _ l r | list _ _ l r =>
    funext ρ
    simp only [enclose, Tree.denote, l, r]
    rfl
  | app _ _ l r | letIn _ _ _ l r =>
    funext ρ
    simp only [enclose, Tree.denote, l, r]

private theorem restricted {q n} {qs : Fin n → Site []}
    (tag : Installed h.declarations env.visible [] q qs) : False := by
  cases tag with
  | atom _ f _ _ active rule | step _ f _ _ _ active rule =>
    rw [← f.rules_eq] at active
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp active
    exact rule

theorem checked (c : Elaboration.Checked h.declarations env.visible [] ls Γ e a) :
    ∃ u : Tree h.declarations.lookup env.visible [] (ordinary []) ls Γ e a, u.emit noForms = c.term := by
  obtain ⟨t, _, eq⟩ := checked_tree c
  let f : Forms.Map (Installed h.declarations env.visible []) (ordinary []) := fun tag => (restricted tag).elim
  refine ⟨t.mapForms f, (t.emit_mapForms f noForms).trans ?_⟩
  have same : @Eq (Handler (Installed h.declarations env.visible []) (Site.Code h.declarations.frag))
      (Handler.pull f noForms) Installed.code := by
    funext q n qs tag
    exact (restricted tag).elim
  rw [same, eq]

theorem unannotate (ann : Option Surface.Ty) (src : Surface.Expr)
    (t : Tree h.declarations.lookup env.visible [] (ordinary []) ls Γ (Elaboration.annotate ann src).val a) :
    (∀ ty ∈ ann, Elaboration.Annotation.Fits env.visible [] ty a) ∧
    ∃ u : Tree h.declarations.lookup env.visible [] (ordinary []) ls Γ src.val a, u.emit noForms = t.emit noForms := by
  cases ann with
  | none => exact ⟨by simp, t, rfl⟩
  | some ty =>
    change Tree h.declarations.lookup env.visible [] (ordinary []) ls Γ (.typed src ty) a at t
    cases t with
    | form op _ => exact nomatch op
    | typed ht u => exact ⟨by simpa using ht, u, rfl⟩

end Silmaril.Logic.Lem.Recursion.Source.Written.Proofs
