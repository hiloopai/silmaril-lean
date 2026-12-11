module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Proofs
open Core
variable {a : Family} {i : a.Id} {c : a.G.Tag i} {F : Fragment} {I : TypeModel}
  {d : Nat} {Γ : Ctx 0 d} {x y : Ty 0} (M : @Model I F) (δ : TyEnv 0) (ρ : Env δ Γ)

private theorem atVar (u : Names a i c) (f : a.Table δ) (z : Val δ (a.self i)) (xs : Inputs δ a i c) (vs : a.Args δ)
    (j : Fin (locals u).length) (b : Option (Binder a i c)) (h : input u j = b) :
    (cast (congrArg (fun t => Term F (ctx u) (slotTy t)) h) (.var j)).eval M δ (env u δ f z xs vs) =
      slotValue δ f z xs vs b := by cases h; rfl

private theorem variable_eq (u : Names a i c) (f : a.Table δ) (z : Val δ (a.self i)) (xs : Inputs δ a i c) (vs : a.Args δ)
    (b : Binder a i c) : (var u b).eval M δ (env u δ f z xs vs) = b.value δ f xs vs := by
  unfold var
  exact atVar M δ u f z xs vs _ (some b) (List.getElem_idxOf _)

private theorem lifted (v : Term F Γ x) (z : Val δ y) :
    (lift v y).eval M δ (ρ.push z) = v.eval M δ ρ :=
  Indreln.Binders.eval_rename ..

private theorem compose {k : Nat} (pre : Fin k → Ty 0) (f : Term F Γ (Ty.arrows pre x))
    (g : Term F Γ (.arr x y)) :
    (after pre f g).eval M δ ρ =
      Curried.curry δ pre y (fun args => g.eval M δ ρ (Curried.uncurry δ pre x (f.eval M δ ρ) args)) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    funext t
    simp only [after, Term.eval, ih, lifted]
    erw [lifted M δ ρ f (y := pre 0) t]
    rfl

variable (m : MapSymbol F) (D : Hom Data.fragment F)
  (mapped : ∀ α, M _ m α = List.map) (products : M.reduct D = Data.model)
include mapped in
private theorem map_eq (x y : Ty 0) : (mapTerm m x y).eval M δ ρ = List.map := by
  change M _ m (fun i => (if i.val = 0 then x else y).denote δ) = _
  rw [mapped]
  rfl

private theorem callback_eq (g : Term F Γ (.arr x y)) (b : Bool) :
    (callback b g).eval M δ ρ = g.eval M δ ρ := by
  cases b
  · rfl
  · funext x
    simp only [callback, ↓reduceIte, Term.eval, lifted]
    rfl

include products in
private theorem project_eq (g : Term F Γ (.arr x y)) (l : Ty 0) :
    (project D l g).eval M δ ρ = fun p => g.eval M δ ρ p.2 := by
  funext p
  simp only [project, Term.eval, lifted, Term.eval_map, products, Data.eval_snd]
  rfl

include products in
private theorem retain_eq (g : Term F Γ (.arr x y)) (l : Ty 0) :
    (retain D l g).eval M δ ρ = fun p => (p.1, g.eval M δ ρ p.2) := by
  funext p
  simp only [retain, Term.eval, lifted, Term.eval_map, products, Data.eval_snd, Data.eval_fst, Data.eval_pair]
  rfl

include products mapped in
private theorem action_eq {s : Datatype.Field a.H} (r : Read a s) (v : Term F Γ (s.type Fin.elim0)) (e : Bool)
    (f : a.Table δ) (vs : a.Args δ) :
    (action D m e r v).eval M δ ρ (fun z => f r.target z vs) =
      r.value δ Collect.standard f (v.eval M δ ρ) vs := by
  cases r <;> simp only [action, Term.eval, Read.target] <;> erw [lifted M δ ρ v]
  · rfl
  · erw [map_eq M δ _ m mapped, callback_eq]; rfl
  · erw [map_eq M δ _ m mapped, project_eq M δ _ D products]; rfl
  · erw [map_eq M δ _ m mapped, retain_eq M δ _ D products]; rfl

include products mapped in
theorem replacement_eq (u : Names a i c) (e : Bool) (f : a.Table δ) (z : Val δ (a.self i)) (xs : Inputs δ a i c) (vs : a.Args δ)
    (b : Local a i c) :
    (replacement u D m e b).eval M δ (env u δ f z xs vs) =
      b.value δ xs vs (fun j r => r.value δ Collect.standard f (xs j)) := by
  cases b with
  | parameter k => exact variable_eq M δ u f z xs vs (.param k)
  | field j => exact variable_eq M δ u f z xs vs (.field j)
  | call j r =>
    simp only [replacement, Local.value]
    erw [compose]
    refine congrArg _ (funext fun next => ?_)
    erw [variable_eq]
    simp only [Binder.value]
    erw [Curried.uncurry_curry]
    erw [action_eq M δ (env u δ f z xs vs) m D mapped products r _ e f next, variable_eq]
    rfl

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Proofs
