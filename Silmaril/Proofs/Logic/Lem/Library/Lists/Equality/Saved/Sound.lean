module

public import Silmaril.Logic.Lem.Library.Lists.Equality.Saved.Defs

public section
namespace Silmaril.Logic.Lem.Library.Lists.Equality.Saved.Proofs
open Core Elaboration Recursion.Spine.Ordered
variable {w : World} (v : Checked w) (on : w.rules.isSome) (δ : TyEnv 1)
set_option maxRecDepth 4096

private abbrev Fn (α : Type) := (α → α → Bool) → List α → List α → Bool

private def start {α : Type} : Fn α := fun _ _ ys => ys.isEmpty

private def roll {α : Type} (x : α) (p : List α × Fn α) : List α × Fn α :=
  (x :: p.1, fun e _ ys =>
    match ys with | [] => false | y :: yt => e x y && p.2 e p.1 yt)

include on in
private theorem pick {d} {Γ : Ctx 1 d} (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    (inspect w.data w.lists elt ty).eval w.runtime δ ρ =
      fun xs z c => List.casesOn (motive := fun _ => Fn (δ 0).carrier) xs z c := by
  let _ := w.types
  funext xs z c
  exact inspect_eval w.data w.lists w.runtime (w.dataLaw on) (w.listsLaw on) δ ρ xs z c

include on in
private theorem base_eq {d} {Γ : Ctx 1 d} (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    (base w).eval w.runtime δ ρ = @start (δ 0).carrier := by
  let _ := w.types
  simp only [base, Term.eval]
  funext e xs ys
  erw [pick on δ]
  cases ys <;> rfl

include on in
private theorem step_eq {d} {Γ : Ctx 1 d} (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    (step w).eval w.runtime δ ρ = @roll (δ 0).carrier := by
  let _ := w.types
  simp only [step, Term.eval, Term.eval_map, w.dataLaw on, w.listsLaw on]
  funext x p
  apply Prod.ext
  · rfl
  · funext e xs ys
    change (inspect w.data w.lists elt ty).eval w.runtime δ (((((ρ.push x).push p).push e).push xs).push ys) ys _ _ e xs ys = _
    erw [pick on δ]
    cases ys with
    | nil => rfl
    | cons y yt =>
      change (if (show Bool from e x y) then ((Data.snd items ty).map w.data).eval w.runtime δ _ p e p.1 yt else false) = _
      erw [Term.eval_map, w.dataLaw on]
      exact (show ∀ a b : Bool, (if a then b else false) = (a && b) by decide) _ _

private theorem recur {α} (xs : List α) (e : α → α → Bool) (l ys : List α) :
    (xs.foldr roll ([], start)).2 e l ys = Classes.Examples.listEqualBy e xs ys := by
  induction xs generalizing l ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      let p := xs.foldr roll ([], start)
      exact congrArg (fun b => e x y && b) (ih p.1 ys)

include on in
theorem equation : w.runtime _ v.sym δ = @Classes.Examples.listEqualBy (δ 0).carrier := by
  let _ := w.types
  rw [v.agrees]
  simp only [body, Term.value, Term.eval, Term.eval_map, w.dataLaw on, w.listsLaw on, base_eq on, step_eq on]
  funext e xs ys
  erw [Term.eval_map, Term.eval_map, w.dataLaw on, w.listsLaw on]
  exact recur xs e xs ys

end Silmaril.Logic.Lem.Library.Lists.Equality.Saved.Proofs
