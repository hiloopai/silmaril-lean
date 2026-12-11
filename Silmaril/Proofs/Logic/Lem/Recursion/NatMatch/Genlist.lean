module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Genlist.Defs
import Silmaril.Logic.Lem.Library.Lists.Equations.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch.Genlist.Proofs
open Core
open scoped Shallow
set_option maxRecDepth 40000

variable {α : Type}

theorem agrees_iff (op : α → List α → List α) :
    generate op = expected ↔ ∀ x xs, op x xs = xs ++ [x] := by
  constructor
  · intro same x xs
    let f (i : Nat) := xs[i]?.getD x
    have seq : expected f xs.length = xs := by
      apply List.ext_getElem
      · simp [expected]
      · intro i _ hi; simp [expected, f, hi]
    have last : f xs.length = x := by simp [f]
    have step := generate.eq_2 op f xs.length
    rw [same, last, seq] at step
    rw [← step]
    simp only [expected, List.range_succ, List.map_append, List.map_singleton, last]
    exact congrArg (· ++ [x]) seq
  · intro snoc
    funext mk n
    exact Library.Lists.Equations.genlist_eq (generate op mk) mk rfl (fun _ => snoc _ _) n

private def table (xs : List α) : List α × (List α → List α → List α) :=
  xs.foldr (fun x p => (x :: p.1, fun _ ys => x :: p.2 p.1 ys)) ([], fun _ ys => ys)

private def put (x : α) (xs : List α) := (table xs).2 xs [x]

private theorem put_eq (x : α) (xs : List α) : put x xs = xs ++ [x] := by
  apply Library.Lists.Equations.snoc_eq (fun l r => (table l).2 l r) (fun _ => rfl)
  intro h t r
  cases t <;> rfl

variable (isa : Bool) (δ : TyEnv 1)

private theorem code : value isa δ = generate put := by cases isa <;> lem_rfl

theorem linked : value isa δ = @expected (δ 0).carrier :=
  (code isa δ).trans ((agrees_iff put).mpr put_eq)

end Silmaril.Logic.Lem.Recursion.NatMatch.Genlist.Proofs
