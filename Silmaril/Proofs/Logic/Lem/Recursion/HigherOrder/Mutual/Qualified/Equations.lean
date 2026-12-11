module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Order

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Proofs
open Core Indreln.Binders

variable {n k : Nat} {T : TypeModel} {S : Signature n k} {p : Prefix n} {F : Fragment}

public theorem values (p : Prefix n) (b : Ty n) {δ : TyEnv n} (ds : @Env _ _ T δ p.domains) :
    p.bindings.values ds = (p.scheme b).arguments ds := by
  have e : (p.scheme b).bindings = p.bindings.rename (inner Fin.elim0 p.domains) := by
    funext r
    unfold Classes.Qualified.bindings Classes.Bindings.rename Prefix.bindings
    split <;> rfl
  unfold Classes.Qualified.arguments
  erw [e, Classes.Bindings.values_rename, pull_inner]

public theorem close (M : @Model T F) (δ : TyEnv n) (i : Fin k)
    (u : Term F (under (ctx S) p.domains) (ctx S i))
    (f : Table (shared S p) δ Id) (ds : Env δ p.domains) :
    Curried.uncurry δ p.domains (ctx S i) ((Qualified.close S p i u).eval M δ (env f)) ds =
      u.eval M δ (extend (locals S p f ds) ds) := by
  let Γ := ctx (shared S p)
  let ρ := extend (env f) ds
  have args : (fun j => ((inner Γ p.domains).var j).eval M δ ρ) = ds := by
    funext j
    exact (eval_rename M δ (.var j) (inner Γ p.domains) ρ).trans (congrFun (pull_inner δ (env f) ds) j)
  have funcs (j) : ((outer Γ p.domains).var j).eval M δ ρ = env f j :=
    (eval_rename M δ (.var j) (outer Γ p.domains) ρ).trans (congrFun (pull_outer δ (env f) ds) j)
  have sends : (fun j => (Term.apps (as := p.domains) (b := ctx S j)
      ((outer Γ p.domains).var j) (inner Γ p.domains).var).eval M δ ρ) = locals S p f ds := by
    funext j
    erw [Term.eval_apps, args, funcs]
    rfl
  unfold Qualified.close
  erw [Classes.eval_abstractArgs, Term.eval_apps, args, Directives.Inline.eval_subst, sends,
    Classes.eval_abstractArgs]

public theorem targets (a : Orders S p) (u : Bodies F (shared S p)) (N : @Model T (F.sum a.publicSig.fragment)) :
    ClosedTargets (a.sides u) N ↔ solutions u ⟨T, N.reduct Hom.left⟩ (a.toShared (N.reduct Hom.right)) := by
  let v := a.toShared (N.reduct Hom.right)
  have ref (i δ) : (a.ref i).value N δ = env ((shared S p).table v δ) i :=
    congrFun (CrossTarget.Order.Alignment.Proofs.wrapper_family (a.align i) N (.inr (.fn i))) δ
  have rhs (i δ) : (a.sides u i).2.value N δ =
      (u i).eval (N.reduct Hom.left) δ (env ((shared S p).table v δ)) := by
    unfold Orders.sides Term.value
    erw [Directives.Inline.eval_subst, Term.eval_map, funext (fun j => ref j δ)]
  rw [closedTargets_iff]
  constructor
  · intro eq δ
    funext z
    exact congrFun ((rhs z.1 δ).symm.trans ((eq z.1 δ).symm.trans (ref z.1 δ))) z.2
  · intro eq i δ
    exact (ref i δ).trans ((funext fun x => (congrFun (eq δ) ⟨i,x⟩).symm).trans (rhs i δ).symm)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Proofs
