module

public import Silmaril.Logic.Lem.Recursion.Examples.Machine.Meaning
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Machine.Proofs
open Core Library.Collections.Sets.Iteration
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] project value
variable (isa : Bool) (δ : TyEnv 1)

private def kernel (f : Carrier isa δ → Carrier isa δ) : Recursion.Iteration.Loop (Carrier isa δ) :=
  ⟨fun x => (carriers isa).subset δ (f x) x,
   fun x => ((carriers isa).executable (target isa) none .union).get rfl δ (f x) x⟩

private theorem code :
    (value isa .fix).apply δ = fun _ n f => (kernel isa δ f).bounded n := by
  cases isa <;> lem_rfl

theorem fix_eq : (value isa .fix).apply δ = expected isa .fix δ := by
  rw [code]
  funext _ n f x
  let g := (kernel isa δ f).bounded
  have h := (bounded_iff (carriers isa) (target isa) δ f g).mp ⟨rfl, fun _ => rfl⟩
  apply (elements isa δ).eq_symm_apply.mpr
  simpa only [decoded, Function.comp_apply, Equiv.symm_apply_apply] using congrFun (h n) (elements isa δ x)

end
end Silmaril.Logic.Lem.Recursion.Examples.Machine.Proofs
