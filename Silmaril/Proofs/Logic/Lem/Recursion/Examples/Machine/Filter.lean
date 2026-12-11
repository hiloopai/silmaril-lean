module

public import Silmaril.Logic.Lem.Recursion.Examples.Machine.Meaning
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Machine.Proofs
open Core Library.Structural
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] project value
variable (isa : Bool) (δ : TyEnv 2)

private abbrev B := (δ 1).carrier
private abbrev A := (δ 0).carrier
private abbrev MB := @Val _ (types isa) δ (Maybe.ty (.param 1))

private def choose (someTag noneTag : Bool) (y : B δ) (xs : List (B δ)) :=
  if (if someTag then true else false) then y :: xs
  else if (if noneTag then true else false) then xs else y :: xs

private def step (x : MB isa δ) (xs : List (B δ)) : List (B δ) :=
  let η : TyEnv 1 := fun _ => δ 1
  let hit (i : Fin 2) := Library.Structural.Source.test (original isa) (profile isa) Fin.elim0 η 0 i x
  let y := Library.Structural.Source.project (original isa) (profile isa) Fin.elim0 η 0 (1 : Fin 2) x (0 : Fin 1)
  choose δ (hit 1) (hit 0) y xs

private theorem step_rep (x : Option (B δ)) (xs : List (B δ)) :
    step isa δ (reprOption isa δ (.param 1) x) xs = x.elim xs (· :: xs) := by
  change step isa δ (Maybe.pack (law isa) (fun _ => δ 1) x) xs = _
  dsimp only [step]
  erw [Library.Structural.Source.test_eq, Library.Structural.Source.test_eq, Library.Structural.Source.project_eq]
  cases x <;> unfold Maybe.pack <;> erw [(law isa).test_make, (law isa).test_make]
  · rfl
  · erw [(law isa).select_make]; rfl

private def table (xs : List (A δ)) :
    List (A δ) × ((A δ → MB isa δ) → List (A δ) → List (B δ)) :=
  xs.foldr (fun x p => (x :: p.1, fun f _ => step isa δ (f x) (p.2 f p.1))) ([], fun _ _ => [])

private theorem code (f : A δ → MB isa δ) (xs : List (A δ)) :
    (value isa .optMap).apply δ f xs = (table isa δ xs).2 f xs := by cases isa <;> lem_rfl

private theorem table_eq (f : A δ → MB isa δ) (xs l : List (A δ)) :
    (table isa δ xs).2 f l = xs.filterMap (fun x => (reprOption isa δ (.param 1)).symm (f x)) := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    let u := reprOption isa δ (.param 1)
    let p := table isa δ xs
    change step isa δ (f x) (p.2 f p.1) = _
    erw [ih, ← u.apply_symm_apply (f x), step_rep, List.filterMap_cons]
    cases (reprOption isa δ (.param 1)).symm (f x) <;> rfl

theorem opt_eq : (value isa .optMap).apply δ = expected isa .optMap δ :=
  funext fun f => funext fun xs => (code isa δ f xs).trans (table_eq isa δ f xs xs)

end
end Silmaril.Logic.Lem.Recursion.Examples.Machine.Proofs
