module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Two unfoldings determine every entry of the parsed group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes
open Core
open scoped Shallow

section
variable (isa : Bool) {T : TypeModel} (M : @Model T (previous isa).frag) (δ : TyEnv 2)
    (hd : M.reduct (previous isa).data = Data.model)

include hd in
theorem step_eq : step (origin isa).bodies M δ = unfoldOnce δ := Proofs.step_eq isa M δ hd

def solution : Solution (origin isa).bodies M δ :=
  ⟨answer δ, fun f => by rw [step_eq isa M δ hd]; exact Proofs.unique δ f⟩

end

variable (isa : Bool) {T : TypeModel}

theorem generic_data : (@Elaboration.World.model (previous isa) T).reduct (previous isa).data = Data.model := by
  cases isa <;> lem_rfl

def implementation : Implementation (previous isa) (origin isa).bodies where
  runtime := fun δ => solution isa _ δ ((previous isa).dataLaw (by rw [on]; rfl))
  generic := fun [_] δ => solution isa _ δ (generic_data isa)

def installation : Elaboration.Installation (previous isa) (scope isa) decl pub :=
  let sub := Elaboration.Component.right (a := Classes.Adapter.rules (target isa))
    (b := rules (target isa)) (D := .unit) rfl
  (origin isa).install (cls isa) sub.rules (on isa) (implementation isa) (clauses isa) (by cases isa <;> lem_rfl)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes
