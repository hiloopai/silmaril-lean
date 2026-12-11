module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Scope

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Proofs
open Core Reconstruction.Expression
open Elaboration (Scope World Namespace)

variable {ps : List String} {w : World} {env : Scope} {bs : List Binding} {h : Header w env bs ps} {I : TypeModel}
  {ns : Namespace} {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.Expr} {a b : Ty ps.length}
  {N : Model (w.frag.sum h.sig.fragment)} (data : (N.reduct Hom.left).reduct w.data = Data.model)
  (lists : (N.reduct Hom.left).reduct w.lists = Lists.model) (δ : TyEnv ps.length)

include data lists in
theorem plain {t : Term h.declarations.frag Γ a} (u : Plain h ls Γ e t) :
    value (u.rhs (ns := ns)) N δ = t.eval N δ := by
  let f : Forms.Map (Reconstruction.Expression.ordinary ps) (ListMatch env.visible) := fun op => nomatch op
  have same : @Eq (Handler (Reconstruction.Expression.ordinary ps) (Site.Value δ))
      (Handler.pull f (ListMatch.meaning δ)) noForms := by
    funext q n qs op; exact nomatch op
  refine (denote_enclose (u.tree.mapForms f) N δ (ListMatch.meaning δ)).trans ?_
  refine (u.tree.denote_mapForms (ps := ps) N δ f (ListMatch.meaning δ)).trans ?_
  rw [same]
  exact (u.tree.ordinary_eval (ps := ps) δ data lists).symm.trans (congrArg (Term.eval N δ) u.exactTerm)

variable {src : Binding}

theorem matched_value (c : Cases h src a b)
    (l : RHS h ns [c.param] (one (.list a)) c.base b)
    (r : RHS h ns [c.tl, c.hd, c.param] (stepCtx a) c.step b) :
    value (matched c l r) N δ = select (value l N δ) (value r N δ) := by
  cases c with
  | mk _ _ _ _ _ _ _ _ _ rev _ _ _ => cases rev <;> rfl

private theorem select_cast {t : Ty ps.length} (eq : .list a = t) (c : Cases h src a b)
    (xs : List (Val δ a)) :
    let f := h.sig.table (N.reduct Hom.right) δ
    let j := (show Rules _ _ t b from eq ▸ c.rules).select δ (Cases.input eq δ xs)
    j.body.run (N.reduct Hom.left) f j.env =
      (c.rules.select δ xs).body.run (N.reduct Hom.left) f (c.rules.select δ xs).env := by
  cases eq; rfl

variable {g : Group w.frag h.sig} {i : Fin h.names.length}

include data lists in
theorem unfolding (job : At h g src i ls Γ) (ρ : Env δ Γ) :
    value (job.tree (ns := ns)) N δ ρ =
      g.step (N.reduct Hom.left) (h.sig.table (N.reduct Hom.right) δ) ⟨i, job.input δ ρ⟩ := by
  cases job with
  | row p r hr _ u =>
    change value (u.rhs (ns := ns)) N δ ρ = g.step (N.reduct Hom.left) (h.sig.table (N.reduct Hom.right) δ)
      ⟨i, r.clause.pattern.eval builtinModel δ ρ⟩
    dsimp only [Group.step, Group.frame]
    rw [(g.rules i).select_pattern δ r.clause hr ρ, plain data lists]
    exact r.demand.eval N data δ ρ
  | @cases a eq c hr z v =>
    have envEq : ρ = (emptyEnv δ).push (a := .list a) (ρ 0) := by
      funext i; exact Fin.cases rfl (fun j => j.elim0) i
    dsimp only [At.tree, At.input, Group.step, Group.frame]
    rw [hr, select_cast (N := N) δ eq c (ρ 0), c.run_value N δ data lists (ρ 0),
      matched_value, plain data lists, plain data lists]
    conv_lhs => rw [envEq]
    generalize ρ 0 = xs
    change List (Val δ a) at xs
    cases xs <;> rfl

end Silmaril.Logic.Lem.Recursion.Source.Written.Proofs
