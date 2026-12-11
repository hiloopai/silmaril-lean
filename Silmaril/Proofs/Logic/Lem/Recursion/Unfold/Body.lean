module

public import Silmaril.Logic.Lem.Recursion.Unfold.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Proofs.Logic.Lem.Recursion.Unfold.Domain

/-! # Reduction of the checked sum and pair patterns -/

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Proofs
open Core Library.Structural
open Library.Structural.Source (sizes test project)
open scoped Shallow
set_option maxRecDepth 40000

section
variable {P : Datatype.Adapter.Prepared} {old : List TypeCtor} (c : Variant P old) (α : TyEnv 1)
  {B : Type} (emit : (α 0).carrier → List B)

private def selectRow (a b : Bool) (q : (α 0).carrier) : List B :=
  if (if a then true else false) then emit q
  else if (if b then true else false) then [] else emit q

private def rows (ν : Fin 0 → Nat) (v : @Val _ P.types α ((Maybe.header old).self ν 0)) : List B :=
  let hit (i : Fin 2) := test (c.original c.law) c.eq ν α 0 i v
  let q := project (c.original c.law) c.eq ν α 0 (1 : Fin 2) v (0 : Fin 1)
  selectRow α emit (hit 1) (hit 0) q

private theorem rows_reprAt (ν : Fin 0 → Nat) (z : Option (α 0).carrier) :
    rows c α emit ν (reprAt c ν α z) = z.elim [] emit := by
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
  change rows c α emit Fin.elim0 (Maybe.pack c.law α z) = _
  dsimp only [rows]
  erw [Library.Structural.Source.test_eq, Library.Structural.Source.test_eq, Library.Structural.Source.project_eq]
  cases z <;> unfold Maybe.pack <;> erw [c.law.test_make, c.law.test_make]
  · rfl
  · erw [c.law.select_make]; rfl
end

attribute [local irreducible] variant
variable (isa : Bool) (δ : TyEnv 2) (g : Candidate isa δ)
  (f : Producer isa δ) (x : State δ)

private theorem code :
    step isa δ g f x = rows (variant isa) (params (types isa) δ)
      (fun (q : Item δ × State δ) => q.1 :: g f q.2) sizes (f x) := by
  cases isa <;> lem_rfl

theorem step_eq : step isa δ g f x = (next isa δ f x).elim [] (fun q => q.1 :: g f q.2) := by
  rw [code]
  let z := next isa δ f x
  have e : f x = rep (variant isa) δ z := ((rep (variant isa) δ).apply_symm_apply (f x)).symm
  rw [e]
  exact rows_reprAt (variant isa) (params (types isa) δ) _ sizes z

theorem certified_iff (wf : WellFounded (Follows (next isa δ f))) :
    (∀ x, g f x = step isa δ g f x) ↔ ∀ x, g f x = collect (next isa δ f) x (wf.apply x) := by
  simp only [step_eq]
  let p := next isa δ f
  constructor
  · intro h x
    exact (guarded_iff p (g f)).mp (fun x _ => h x) x _ (collect_trace p x _)
  · intro h x
    apply (guarded_iff p (g f)).mpr _ x (wf.apply x)
    intro z ys t
    rw [h z]
    exact unique p (collect_trace p z _) t

theorem repeat_ne : g (repeatState isa δ) x ≠ step isa δ g (repeatState isa δ) x := by
  have e : next isa δ (repeatState isa δ) x = some ((δ 1).point, x) :=
    (rep (variant isa) δ).symm_apply_apply _
  rw [step_eq, e]
  intro h
  have n := congrArg List.length h
  exact Nat.ne_of_lt (Nat.lt_succ_self _) n

theorem rejected :
    Lem.Standard.linkSources (target isa) sources =
      .error ⟨binding.body.span, "expected a parameter match with nil then cons"⟩ := by
  unfold Lem.Standard.linkSources; split
  · rename_i e eq; cases eq.symm.trans inputs.property
  · rename_i fs eq; cases Except.ok.inj (eq.symm.trans inputs.property)
    cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Recursion.Unfold.Proofs
