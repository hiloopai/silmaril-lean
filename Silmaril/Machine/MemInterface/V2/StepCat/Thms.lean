module

public import Silmaril.Machine.MemInterface.V2.StepCat.Defs

/-!
# Structural lemmas for the step-model category

These lemmas expose the definitional behaviour of identity and composition
in `StepCat I`.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.StepCat

open CategoryTheory MemInterface

variable {I : Interface}

/-! ## Category lemmas -/

@[simp]
theorem id_fn (M : StepModel I) : (𝟙 M : M ⟶ M).fn = id := rfl

@[simp]
theorem comp_fn {M N P : StepModel I} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).fn = g.fn ∘ f.fn := rfl

@[simp]
theorem id_step (M : StepModel I) (s : M.State) (c : I.Cmd) :
    M.step ((𝟙 M : M ⟶ M).fn s) c = M.step s c := rfl

@[simp]
theorem comp_step {M N P : StepModel I} (f : M ⟶ N) (g : N ⟶ P)
    (s : M.State) (c : I.Cmd) :
    P.step ((f ≫ g).fn s) c = Prod.map id g.fn (N.step (f.fn s) c) := by
  simp [g.comm (f.fn s) c]

/-! ## Step-preservation components -/

/-- The reply component of the step-preservation equation for a morphism `f`. -/
theorem reply_comm_eq {M N : StepModel I} (f : M ⟶ N)
    (s : M.State) (c : I.Cmd) :
    (N.step (f.fn s) c).1 = (M.step s c).1 :=
  StepHom.reply_comm f s c

/-- The successor component of the step-preservation equation for `f`. -/
theorem succ_comm_eq {M N : StepModel I} (f : M ⟶ N)
    (s : M.State) (c : I.Cmd) :
    f.fn (M.step s c).2 = (N.step (f.fn s) c).2 :=
  StepHom.succ_comm f s c

end Silmaril.Machine.MemInterface.V2.StepCat
