module

public import Silmaril.Logic.Lem.Directives.Family.Patterns.Fields

public section
namespace Silmaril.Logic.Lem.Directives.Family.Fields.Proofs
open Core Indreln.Binders
variable {n k d : Nat} {F : Fragment} {Γ : Ctx n d} {a : Ty n}

variable {D : TypeModel} {M : Model F} (ops : Pattern.Includes M Data.model)
    (δ : TyEnv n) (ρ : Env δ Γ) (ts : Ctx n k)

theorem eval_tuple (xs : ∀ j, Term F Γ (ts j)) :
    (tuple ops.hom ts xs).eval M δ ρ = Datatype.Payload.encode δ ts (fun j => (xs j).eval M δ ρ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      erw [tuple, Term.eval, Term.eval, Pattern.Includes.eval, Data.eval_pair, ih]
      rfl

theorem eval_applyTuple (f : Term F Γ (Ty.arrows ts a)) (x : Term F Γ (Datatype.Payload.type ts))
    (xs : Env δ ts) (e : x.eval M δ ρ = Datatype.Payload.encode δ ts xs) :
    (applyTuple ops.hom ts f x).eval M δ ρ = Curried.uncurry δ ts a (f.eval M δ ρ) xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => erw [applyTuple.eq_2, Term.eval, e]; rfl
    | succ k =>
      erw [applyTuple.eq_3, ih _ _ _ (Fin.tail xs)]
      · erw [Term.eval, Term.eval, Pattern.Includes.eval, Data.eval_fst, e]
        rfl
      · erw [Term.eval, Pattern.Includes.eval, Data.eval_snd, e]
        rfl

theorem pack_value (xs : Env δ ts) :
    Curried.uncurry δ ts _ ((pack ops.hom ts).value M δ) xs = Datatype.Payload.encode δ ts xs := by
  erw [pack, Term.value, Classes.eval_abstractArgs, eval_tuple]
  simp only [eval_rename, Term.eval, pull_inner]

theorem build_value (ctor : Pattern.Closed F (Ty.arrows ts a)) (xs : Env δ ts) :
    (build ops.hom ts ctor).value M δ (Datatype.Payload.encode δ ts xs) =
      Curried.uncurry δ ts a (ctor.value M δ) xs := by
  erw [build, Term.value, Term.eval]
  refine (eval_applyTuple ops δ _ ts _ _ xs ?_).trans ?_
  · rfl
  erw [eval_rename]
  have empty (env : Env δ (Fin.elim0 : Ctx n 0)) : env = fun i => i.elim0 := funext fun i => i.elim0
  exact congrArg (fun ρ => Curried.uncurry δ ts a (ctor.eval M δ ρ) xs) (empty _)

end Silmaril.Logic.Lem.Directives.Family.Fields.Proofs
