module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Source
public import Silmaril.Logic.Lem.Datatype.Operators.Transport

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Proofs
open Core Indreln.Binders

variable {k n d m : Nat} {F : Fragment} {D : TypeModel} {Γ : Ctx n d} {Δ : Ctx n m}

private theorem cast_eval (M : @Model D F) (δ : TyEnv n) (ρ : Env δ Γ)
    {a b : Ty n} (e : a = b) (t : Term F Γ a) :
    (e ▸ t : Term F Γ b).eval M δ ρ = (e ▸ t.eval M δ ρ : Val δ b) := by cases e; rfl

private theorem eval_var (M : @Model D F) (δ : TyEnv n) (ρ : Env δ Δ) (r : Ren Γ Δ) (i) :
    (r.var i).eval M δ ρ = r.pull ρ i := cast_eval M δ ρ (r i).2 (.var _)

private theorem cancel (δ : TyEnv n) {a b : Ty n} (e : a = b) (x : @Val _ D δ b) :
    (e ▸ (e.symm ▸ x : Val δ a) : Val δ b) = x := by cases e; rfl

variable {qualified : Bool} (h : Header k qualified) (i : Fin k) (v : h.Index) (r : ∀ j, h.Route i j)
  (M : @Model D F) (δ : TyEnv h.params.types.length) (f : Table (h.sig v) δ Id) (ds : Env δ (h.domains i v))

private theorem input (x : h.Local i) :
    (h.input i v r x).eval M δ (extend (env f) ds) = h.argument i v r f ds x := by
  cases x with
  | inr d => erw [Header.input, Header.argument, eval_var, pull_inner]
  | inl j =>
    erw [Header.input, Header.argument, Header.observe, Term.eval_apps, cast_eval, eval_var, pull_outer]
    apply congrArg; funext d; erw [eval_rename, pull_inner, eval_var]

public theorem close (t : Term F (Numeric.Source.ctx (h.initial i) v.val) ((h.plain i).scheme.body.erase v.val)) :
    Curried.uncurry δ (h.domains i v) _ ((h.arrows i v) ▸ (h.close i v r t).eval M δ (env f)) ds =
      t.eval M δ (h.locals i v r f ds) := by
  unfold Header.close
  rw [cast_eval, cancel, Classes.eval_abstractArgs, Directives.Inline.eval_subst]
  apply congrArg
  funext j
  simp only [Header.sub, Header.locals, cast_eval, input]

public theorem ext (g : Table (h.sig v) δ Id)
    (same : ∀ i ds, h.observe i v f ds = h.observe i v g ds) : f = g := by
  have atRow (i) : env f i = env g i := by
    have e := (Datatype.uncurried δ (h.domains i v) _).injective (funext (same i))
    exact eq_of_heq ((eqRec_heq _ _).symm.trans ((heq_of_eq e).trans (eqRec_heq _ _)))
  exact funext fun x => congrFun (atRow x.1) x.2

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Proofs
