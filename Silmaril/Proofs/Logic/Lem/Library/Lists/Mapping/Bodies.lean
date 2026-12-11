module

public import Silmaril.Logic.Lem.Library.Lists.Mapping.Defs
import Silmaril.Logic.Lem.Library.Lists.Equations.Thms

public section
namespace Silmaril.Logic.Lem.Library.Lists.Mapping.Proofs
open Core Elaboration Recursion.Spine Inline.Check
variable {w : World} (on : w.rules.isSome)

private theorem cons (c : ConsLaw w) (δ : TyEnv 2) :
    letI := w.types; (consRef c).eval w.runtime δ = List.cons :=
  letI := w.types
  (cast_eq _ _).trans (c.property (fun i => ((consRef c).args i).denote δ))

private theorem rev (c : Reverse w) (δ : TyEnv 2) :
    letI := w.types; (reverseRef c).eval w.runtime δ = List.reverse :=
  letI := w.types
  (cast_eq _ _).trans (c.property (fun i => ((reverseRef c).args i).denote δ))

private def tailModel (D : TypeModel) : @Model D (decl tailTy)
  | _, .fresh, _ => fun acc f xs => acc.reverse ++ xs.map f

private def countModel (D : TypeModel) : @Model D (decl countTy)
  | _, .fresh, _ => fun f xs _ => xs.map f

private theorem tail_valid (c : ConsLaw w) (r : Reverse w) :
    letI := w.types; (tailArms c r).Valid (w.runtime.sum (tailModel w.types)) := by
  let _ := w.types
  intro δ xs acc f
  cases xs with
  | nil =>
    change acc.reverse ++ [].map f = (reverseRef r).eval w.runtime δ acc
    rw [rev r δ]
    exact (Equations.map_solution f).trNil acc
  | cons x xs =>
    change acc.reverse ++ (x :: xs).map f =
      (show List (Val δ dst) from (consRef c).eval w.runtime δ (f x) acc).reverse ++ xs.map f
    rw [cons c δ]
    exact (Equations.map_solution f).trCons acc x xs

include on in
theorem tail_value (c : ConsLaw w) (r : Reverse w) (q : Compiled (tailArms c r)) (δ : TyEnv 2) :
    letI := w.types; (q.body w.data w.lists).value w.runtime δ = (fun acc f xs => acc.reverse ++ xs.map f) := by
  let _ := w.types
  have v := (q.implements w.data w.lists _ w.runtime (w.dataLaw on) (w.listsLaw on) _).mp (tail_valid c r)
  exact congrFun (congrFun (congrFun v.symm _) .fresh) δ

include on in
private theorem count_valid (c : ConsLaw w) (tr : TailLaw w) (z : Control w.frag) :
    letI := w.types; (countArms c tr z).Valid (w.runtime.sum (countModel w.types)) := by
  let _ := w.types
  have red : (w.runtime.sum (countModel w.types)).reduct Hom.left = w.runtime := rfl
  intro δ xs f
  funext i
  cases xs with
  | nil =>
    simp only [Arms.value, countArms, Term.value, Term.eval, Term.eval_map, red, w.listsLaw on]
    rfl
  | cons x xs =>
    simp only [Arms.value, countArms, Term.eval, Term.eval_map, red, w.dataLaw on, w.listsLaw on]
    let η : Env δ stepScope :=
      (((((Recursion.emptyEnv δ).push (a := src) x).push (a := src.list) xs).push (a := fn) f).push
        (a := src.list) (x :: xs)).push (a := .nat) i
    change (x :: xs).map f = (consRef c).eval w.runtime δ (f x)
      (if (show Bool from z.test.eval w.runtime δ η) then xs.map f else tr.val.value δ [] f xs)
    rw [cons c δ, tr.property δ]
    cases z.test.eval w.runtime δ η <;> rfl

include on in
theorem count_value (c : ConsLaw w) (tr : TailLaw w) (z : Control w.frag)
    (q : Compiled (countArms c tr z)) (δ : TyEnv 2) :
    letI := w.types; (q.body w.data w.lists).value w.runtime δ = (fun f xs _ => xs.map f) := by
  let _ := w.types
  have v := (q.implements w.data w.lists _ w.runtime (w.dataLaw on) (w.listsLaw on) _).mp (count_valid on c tr z)
  exact congrFun (congrFun (congrFun v.symm _) .fresh) δ

theorem map_value (g : CountLaw w) (i : Term w.frag mapScope .nat) (δ : TyEnv 2) :
    letI := w.types; (mapBody g i).value w.runtime δ = List.map := by
  let _ := w.types
  funext f xs
  let η : Env δ mapScope := ((Recursion.emptyEnv δ).push f).push xs
  change g.val.value δ f xs (i.eval w.runtime δ η) = xs.map f
  rw [g.property]

include on in
theorem concat_value (f : Fold.Resolved w .right) (ap : Binary w .append) (δ : TyEnv 1) :
    letI := w.types; (concatBody f ap).value w.runtime δ = List.flatten := by
  let _ := w.types
  have fold : (foldRef f).eval w.runtime δ = @List.foldr (List (δ 0).carrier) (List (δ 0).carrier) :=
    (cast_eq _ _).trans (f.property (fun i => ((foldRef f).args i).denote δ))
  simp only [concatBody, Term.value, Term.eval, Term.eval_map, w.listsLaw on]
  change (foldRef f).eval w.runtime δ (ap.val.value δ) [] = List.flatten
  rw [fold, ap.property δ]
  exact funext Equations.concat_eq

end Silmaril.Logic.Lem.Library.Lists.Mapping.Proofs
