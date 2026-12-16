module

public import Silmaril.SSA.FreydInstitution.Equations

import Silmaril.Proofs.SSA.FreydInstitution.Shape

public section
namespace Silmaril.SSA.FreydInstitution

open _root_.SSA Silmaril.SSA.CalculusInstitution

variable {S T : Sig}

theorem forget_natural (f : SigMap S T) (e : Equation encoded S) :
    forget (encodedMap f e) = directMap f (forget e) :=
  Proofs.SSA.FreydInstitution.forget_natural f e

theorem C_D_iff (e : Equation labelQ S) :
    C (D e) = e ↔ ∃ A, e.judgment.2 = (.arr A, .reg) :=
  Proofs.SSA.FreydInstitution.C_D_iff e

theorem D_not_injective (S : Sig) : ¬ Function.Injective (D (S := S)) :=
  Proofs.SSA.FreydInstitution.D_not_injective S

theorem single_natural (f : SigMap S T) (e : Equation directQ S) :
    encodedMap f (single e) = single (directMap f e) := by
  obtain ⟨a, rfl⟩ := direct_onto e
  rfl

theorem C_natural (f : SigMap S T) (e : Equation directQ S) :
    labelMap f (C e) = C (directMap f e) := by
  apply (equations T).injective
  rw [equations_natural, C, C, Equiv.apply_symm_apply, Equiv.apply_symm_apply, single_natural]

theorem D_map (f : SigMap S T) (e : Equation labelQ S) :
    D (labelMap f e) = directMap f (D e) := by
  rw [D, equations_natural, forget_natural, D]

end Silmaril.SSA.FreydInstitution
