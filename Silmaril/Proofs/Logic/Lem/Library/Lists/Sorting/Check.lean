module

public import Silmaril.Logic.Lem.Library.Lists.Sorting.Check.Defs

/-! Solve the two recursive templates and interpret the quantified implication. -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Sorting.Check.Proofs
open Core Elaboration Recursion.Spine
open Inline.Literal (elt)
open Standard.TheSpec (every)

variable (w : World) {c : w.frag.Const Cons.scheme}

theorem insertValid (on : w.rules.isSome) (hc : ∀ δ, w.runtime _ c δ = List.cons) :
    letI := w.types
    (arms w c).Valid (w.runtime.sum solution) := by
  let _ := w.types
  let M := w.runtime.sum solution
  intro δ xs
  cases xs with
  | nil =>
    intro p e
    change insertBy p e [] = ((seed w).map Hom.left).eval M δ (Recursion.emptyEnv δ) p e []
    erw [Term.eval_map]
    change insertBy p e [] = (seed w).eval w.runtime δ (Recursion.emptyEnv δ) p e []
    simp only [seed, Term.eval, Term.eval_map, w.listsLaw on, Core.Lists.eval_nil, Core.Lists.eval_cons]
    change insertBy p e [] = [e]
    simp [insertBy]
  | cons x xs =>
    intro p e
    change insertBy p e (x :: xs) = (bindSelf (step w c)).eval M δ (((Recursion.emptyEnv δ).push x).push xs) p e (x :: xs)
    erw [bindSelf_eval]
    let η : Env δ ((stepCtx elt).push insertTy) :=
      (((Recursion.emptyEnv δ).push (a := elt) x).push (a := elt.list) xs).push (a := insertTy) insertBy
    change insertBy p e (x :: xs) = (step w c).eval w.runtime δ η p e (x :: xs)
    simp only [step, Term.eval, Term.eval_map, w.dataLaw on]
    change insertBy p e (x :: xs) =
      if (show Bool from p x e) then w.runtime _ c δ x (insertBy p e xs) else w.runtime _ c δ e (w.runtime _ c δ x xs)
    erw [hc δ, insert_cons]
    rfl

variable {w : World} {d : Nat} {Γ : Ctx 1 d}

theorem fold_value (on : w.rules.isSome) (f : Fold.Resolved w .left) (i : Insertion w) (δ : TyEnv 1) :
    @Term.value _ w.types _ _ w.runtime (foldBody f i) δ = insertSortBy := by
  let _ := w.types
  funext p xs
  simp only [foldBody, Term.value, Term.eval, Term.eval_map, w.listsLaw on, Core.Lists.eval_nil]
  change f.val.value (fun k => (foldArgs k).denote δ)
    (fun (l : List (δ 0).carrier) (e : (δ 0).carrier) => i.val.value δ p e l) [] xs = _
  erw [f.property, i.property]
  rfl

variable (tests : Patterns w) (on : w.rules.isSome)

theorem sortedValid :
    letI := w.types
    (sortedArms tests on).Valid (w.runtime.sum sortedSolution) := by
  let _ := w.types
  let M := w.runtime.sum sortedSolution
  intro δ xs
  cases xs with
  | nil => intro p; rfl
  | cons x xs =>
    intro p
    change isSortedBy p (x :: xs) =
      (bindSelf (sortedStep tests on)).eval M δ (((Recursion.emptyEnv δ).push x).push xs) p (x :: xs)
    erw [bindSelf_eval]
    let η : Env δ ((stepCtx elt).push predicateTy) :=
      (((Recursion.emptyEnv δ).push (a := elt) x).push (a := elt.list) xs).push (a := predicateTy) isSortedBy
    change isSortedBy p (x :: xs) = (sortedStep tests on).eval w.runtime δ η p (x :: xs)
    simp only [sortedStep, Term.eval, Pattern.branch, Term.eval_map, w.dataLaw on, tests.agrees]
    cases xs with
    | nil => rfl
    | cons y ys =>
      change (p x y && isSortedBy p (y :: ys)) = if (show Bool from p x y) then isSortedBy p (y :: ys) else false
      cases p x y <;> rfl

variable (L : @Sugar.Library w.types _ w.runtime) (Q : @Sugar.Full w.types _ w.runtime) (r : Resolved w)

variable (δ : TyEnv 1)

private theorem eval_every {a : Ty 1} (ρ : @Env _ _ w.types δ Γ) (b : Term w.frag (Γ.push a) .bool) :
    letI := w.types
    (every L Q b).eval w.runtime δ ρ = true ↔ ∀ x, b.eval w.runtime δ (ρ.push x) = true := by
  let _ := w.types
  simp only [every, Term.eval, Sugar.eval_branch, ↓reduceIte]
  exact Sugar.eval_all δ ρ Q _

private theorem eval_imp (ρ : @Env _ _ w.types δ Γ) (a b c : Term w.frag Γ .bool) :
    letI := w.types
    (lem_app% (L.binary .imp) [lem_app% (L.binary .conj) [a, b], c]).eval w.runtime δ ρ = true ↔
      (a.eval w.runtime δ ρ = true → b.eval w.runtime δ ρ = true → c.eval w.runtime δ ρ = true) := by
  let _ := w.types
  simp only [Term.eval]
  erw [Sugar.eval_binary]
  dsimp only [Sugar.Connective.holds]
  erw [Sugar.eval_binary]
  exact and_imp

theorem matrix_iff (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    (matrix L Q r).eval w.runtime δ ρ = true ↔
      ∀ p : (δ 0).carrier → (δ 0).carrier → Bool, IsTrans _ (R p) → Std.Total (R p) := by
  let _ := w.types
  simp only [matrix, trans, eval_every, eval_imp]
  change (∀ (xs : List (δ 0).carrier) e (p : (δ 0).carrier → (δ 0).carrier → Bool),
    (∀ x y z, R p x y → R p y z → R p x z) →
    r.sorted.val.value δ p xs = true → r.sorted.val.value δ p (r.insert.val.value δ p e xs) = true) ↔ _
  erw [r.sorted.property, r.insert.property]
  exact ⟨fun h p tr => (insert_preserves_iff p).mp fun e xs => h xs e p tr.trans,
    fun h xs e p tr => (insert_preserves_iff p).mpr (h p ⟨tr⟩) e xs⟩

theorem invalid (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    ¬ (matrix L Q r).eval w.runtime δ ρ = true := by
  let _ := w.types
  intro ok
  let p : (δ 0).carrier → (δ 0).carrier → Bool := fun _ _ => false
  have tot := (matrix_iff L Q r δ ρ).mp ok p ⟨fun _ _ _ h _ => h⟩
  exact (tot.total (δ 0).point (δ 0).point).elim Bool.noConfusion Bool.noConfusion

end Silmaril.Logic.Lem.Library.Lists.Sorting.Check.Proofs
