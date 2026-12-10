module

public import Silmaril.Logic.Lem.Recursion.Spine.Partition.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Reduction of the tuple let and ordered constructor rows in the linked fold -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Partition.Proofs
open Core Library.Structural
open Either.Source (params)
open Library.Structural.Source (sizes tag test)
open scoped Shallow
set_option maxRecDepth 40000

section
variable {P : Datatype.Adapter.Prepared} {old : List TypeCtor} (c : Checked P old) (δ : TyEnv 2)

/-- The compiled match defaults to the first row. Tag exhaustiveness
will exclude that branch without constraining off-tag projections. -/
private def selectRow (a b : Bool) (l : (δ 0).carrier) (r : (δ 1).carrier) (p : Output δ) :=
  if (if a then true else false) then (l :: p.1, p.2)
  else if (if b then true else false) then (p.1, r :: p.2)
  else (l :: p.1, p.2)

private def stepAt (ν : Fin 0 → Nat) (x : @Val _ P.types δ ((Either.header old).self ν 0)) (p : Output δ) :
    Output δ :=
  let hit (i : Fin 2) := test (c.original c.law) c.eq ν δ 0 i x
  let l := Library.Structural.Source.project (c.original c.law) c.eq ν δ 0 (0 : Fin 2) x (0 : Fin 1)
  let r := Library.Structural.Source.project (c.original c.law) c.eq ν δ 0 (1 : Fin 2) x (0 : Fin 1)
  selectRow δ (hit 0) (hit 1) l r p

private theorem step_reprAt (ν : Fin 0 → Nat) (x : Item δ) (p : Output δ) :
    stepAt c δ ν (reprAt c ν δ x) p = Sum.elim (fun y => (y :: p.1, p.2)) (fun z => (p.1, z :: p.2)) x := by
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
  change stepAt c δ Fin.elim0 (Either.pack c.law δ x) p = _
  dsimp only [stepAt]
  erw [Library.Structural.Source.test_eq, Library.Structural.Source.test_eq,
    Library.Structural.Source.project_eq, Library.Structural.Source.project_eq]
  cases x <;> unfold Either.pack <;> erw [c.law.test_make, c.law.test_make, c.law.select_make] <;> rfl

private def step (x : Input P.types δ) (p : Output δ) : Output δ :=
  stepAt c (params P.types (k := 0) δ) sizes x p

private theorem step_rep (x : Item δ) (p : Output δ) :
    step c δ (rep c δ x) p = Sum.elim (fun y => (y :: p.1, p.2)) (fun z => (p.1, z :: p.2)) x :=
  step_reprAt c (params P.types (k := 0) δ) sizes x p

private def table (xs : List (Input P.types δ)) : List (Input P.types δ) × (List (Input P.types δ) → Output δ) :=
  xs.foldr (fun x p => (x :: p.1, fun _ => step c δ x (p.2 p.1))) ([], fun _ => ([], []))

private theorem table_value (xs : List (Item δ)) (input : List (Input P.types δ)) :
    (table c δ (xs.map (rep c δ))).2 input = split δ xs := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    let tail := table c δ (xs.map (rep c δ))
    change step c δ (rep c δ x) (tail.2 tail.1) = _
    rw [show tail.2 tail.1 = split δ xs from ih _, step_rep]
    cases x <;> rfl

private theorem table_eq (xs : List (Input P.types δ)) :
    (table c δ xs).2 xs = expected c δ xs := by
  have t := table_value c δ (xs.map (rep c δ).symm) xs
  simpa [expected, List.map_map, Function.comp_def] using t
end

attribute [local irreducible] checked
private theorem code (isa : Bool) (δ : TyEnv 2) (xs : List (Input (types isa) δ)) :
    (value isa).apply δ xs = (table (checked isa) δ xs).2 xs := by cases isa <;> lem_rfl

theorem linked (isa : Bool) (δ : TyEnv 2) :
    (value isa).apply δ = expected (checked isa) δ :=
  funext fun xs => (code isa δ xs).trans (table_eq (checked isa) δ xs)

section
variable {P : Datatype.Adapter.Prepared} {old : List TypeCtor} (c : Checked P old)
  {G : Datatype.Group (Either.header old)} (e : G = Either.group old)
  (ν τ : Fin 0 → Nat) (δ : TyEnv 2)

private def raw (i : Fin 2) : (δ i).carrier → @Val _ P.types δ ((Either.header old).self ν 0) :=
  let r : G.Realizes P.types := e.symm ▸ c.law
  cast (by cases e; rfl) (r.evalOp (G := G) (ν := ν) (c := tag e 0 i) δ .ctor)

private def both (x : Item δ) : @Val _ P.types δ ((Either.header old).self τ 0) :=
  cast (by rw [show ν = τ from Subsingleton.elim _ _]) (x.elim (raw c e ν δ 0) (raw c e ν δ 1))

private theorem both_eq (x : Item δ) : both c e ν τ δ x = reprAt c τ δ x := by
  cases e
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _, show τ = Fin.elim0 from Subsingleton.elim _ _]
  cases x with
  | inl v => exact c.law.ctor_eq Fin.elim0 0 (0 : Fin 2) δ (fun _ => v)
  | inr v => exact c.law.ctor_eq Fin.elim0 0 (1 : Fin 2) δ (fun _ => v)
end


private theorem constructor_code (isa : Bool) (δ : TyEnv 2) (x : Item δ) :
    inject isa δ x = both (checked isa) (checked isa).eq anchor sizes (params (types isa) (k := 0) δ) x := by
  cases isa <;> lem_rfl

theorem inject_eq (isa : Bool) (δ : TyEnv 2) : inject isa δ = rep (checked isa) δ :=
  funext fun x => (constructor_code isa δ x).trans (both_eq ..)

theorem linked_sum (isa : Bool) (δ : TyEnv 2) (xs : List (Item δ)) :
    (value isa).apply δ (xs.map (inject isa δ)) = split δ xs := by
  rw [inject_eq]
  exact (code isa δ _).trans (table_value (checked isa) δ xs _)

private theorem body_eq (isa : Bool) (δ : TyEnv 2) :
    @Term.value _ (types isa) _ _ (runtime isa) (body isa) δ = (value isa).apply δ := by cases isa <;> lem_rfl
theorem body_value (isa : Bool) (δ : TyEnv 2) :
    @Term.value _ (types isa) _ _ (runtime isa) (body isa) δ = expected (checked isa) δ :=
  (body_eq isa δ).trans (linked isa δ)

theorem no_self (isa : Bool) : ∀ r ∈ ToHOL.refs (body isa), r.scheme ≠ ⟨2, ty⟩ := by
  cases isa <;> decide +kernel

theorem clauses (δ : TyEnv 2) (g : List (Item δ) → Output δ) :
    Clauses δ g ↔ g = split δ := by
  constructor
  · rintro ⟨nil, left, right⟩
    funext xs
    induction xs with
    | nil => exact nil
    | cons x xs ih =>
      cases x with
      | inl l => rw [left, ih]; rfl
      | inr r => rw [right, ih]; rfl
  · intro eq; subst g
    exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end Silmaril.Logic.Lem.Recursion.Spine.Partition.Proofs
