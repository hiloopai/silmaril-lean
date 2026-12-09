module

public import Silmaril.Machine.TypedRegister.Access.Defs
import Silmaril.Proofs.Machine.TypedRegister.Access.Footprint

/-!
# Preservation for whole-cell register accesses

Both models accept the same restricted commands but store different states.
The proof for writes uses injectivity of the register inclusion.
-/

@[expose] public section

namespace Silmaril.Machine.TypedRegister.Access

open MemInterface V2.StepCat V2.Free Supported

variable {I A : Type} (Γ : Context I A) (V : A → Type) (P : I → Prop) [DecidableEq I]

/-- The projection commutes with the two independently instantiated step handlers. -/
def projection : StepHom
    (restrict ((signature Γ V).inclusion (inCells Γ V P)) (model Γ V))
    (localModel Γ V P) where
  fn := (Γ.inclusion P).project
  comm s
    | ⟨⟨_, .read⟩, _⟩ => rfl
    | ⟨⟨i, .write x⟩, h⟩ => congrArg (Prod.mk ())
        ((Γ.inclusion P).project_update (Γ.inclusion_embedding P) s ⟨i, h⟩ x).symm

/-- The returned value and every selected cell agree after a whole request tree. -/
theorem run_inclusion {R : Type} (p : FreeI ((signature Γ V).select (inCells Γ V P)) R)
    (s : Γ.State V) :
    run (localModel Γ V P) p ((Γ.inclusion P).project s) =
      Prod.map id (Γ.inclusion P).project
        (run (model Γ V) (translate ((signature Γ V).inclusion (inCells Γ V P)) p) s) :=
  run_translate _ (projection Γ V P) p s

variable {R W : I → Prop} {α : Type}

/-- Every cell outside the write bound retains its initial value. -/
theorem execute_frame (p : Program Γ V R W α) (s : Γ.State V) (j : I) (hj : ¬ W j) :
    (execute Γ V p s).2 j = s j :=
  Proofs.Machine.TypedRegister.Access.execute_frame Γ V p s j hj

/-- For a fixed program, agreement on the read bound suffices for equal results
and continued agreement there. Cells elsewhere can still differ. -/
theorem execute_agree (p : Program Γ V R W α) (s t : Γ.State V)
    (h : ∀ i, R i → s i = t i) :
    (execute Γ V p s).1 = (execute Γ V p t).1 ∧
      ∀ i, R i → (execute Γ V p s).2 i = (execute Γ V p t).2 i :=
  Proofs.Machine.TypedRegister.Access.execute_agree Γ V p s t h

end Silmaril.Machine.TypedRegister.Access
