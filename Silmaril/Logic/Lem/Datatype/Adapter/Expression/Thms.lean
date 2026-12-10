module

public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Defs

/-! # Compile records by supplying all fields in declaration order -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

variable {P : Prepared} {D : TypeModel} {F : Fragment} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {ns : Namespace} {fs : Fields} {R : Record P D ps.length}
  {base : Option (Child F Γ R.branch.self)} {j : R.branch.Slot}
  {M : @Model D F} (f : Pattern.Includes M R.branch.law.model)

def Input.emit : Input R ns fs base j → Term F Γ (R.branch.arg j)
  | .supplied _ _ x => x
  | .omitted old .. => R.branch.get f old.2 j

def Inputs.emit (xs : Inputs R ns fs base) : Term F Γ R.branch.self :=
  (R.branch.intro f).apps fun j => (xs.slots j).emit f

variable (δ : TyEnv ps.length) (ρ : Env δ Γ)

theorem Input.eval_emit (x : Input R ns fs base j) :
    (x.emit f).eval M δ ρ = x.meaning M δ ρ := by
  cases x with
  | supplied => rfl
  | omitted => exact R.branch.selection f δ ρ _ j

theorem Inputs.observe (xs : Inputs R ns fs base) (j : R.branch.Slot) :
    R.branch.project δ ((xs.emit f).eval M δ ρ) j = (xs.slots j).meaning M δ ρ := by
  rw [emit, Term.eval_apps, Branch.introduction, Branch.project_build, Input.eval_emit]

/-- The field equations determine a unique value, including on partial updates. -/
theorem Inputs.unique (xs : Inputs R ns fs base) (v : Val δ R.branch.self)
    (hv : ∀ j, R.branch.project δ v j = (xs.slots j).meaning M δ ρ) :
    v = (xs.emit f).eval M δ ρ :=
  R.branch.extensional δ R.single _ _ fun j => (hv j).trans (xs.observe f δ ρ j).symm

end Silmaril.Logic.Lem.Datatype.Adapter
