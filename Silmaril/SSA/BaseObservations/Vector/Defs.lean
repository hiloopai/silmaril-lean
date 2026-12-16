module

public import Silmaril.SSA.FreshRefill.Run.Thms
public import Silmaril.SSA.BaseObservations.Ghost.Thms
import Silmaril.Proofs.SSA.BaseObservations.Choices

/-! The specification statement of Neel Krishnaswami's λ_lab §4.10.
See NOTICES/KrishnaswamiSSA. The fresh vector and its binder syntax
come from FreshRefill. -/

@[expose] public noncomputable section

namespace SSA.BaseObservations.Vector

open Nom SepAlg Ref FreshRefill

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {A : S.Ty}

/-- Existentially hide distinct names fresh for the entry environment.
They can occur in the result, the final state, both, or neither. -/
def hidden (n : ℕ) (Q : Assn I (A :: context I n Γ)) : Assn I (A :: Γ) where
  sat e := {u | ∃ δ B, Choices I n e.1 (supp e.1) δ B ∧ u ∈ Q.sat (δ, e.2)}
  smul_mem π e u := by
    exact fun ⟨δ, _, hc, hu⟩ => ⟨π • δ, _, Proofs.moved hc π, Q.smul_mem π _ u hu⟩

/-- Exhale the precondition, generate the vector, inhale the postcondition
and return its witness. The unit returned by exhale is unused. -/
def statement (n : ℕ) (P : Assn I Γ) (Q : Assn I (A :: context I n Γ)) :
    RTm I Γ (.arr A) .reg :=
  .exhale .unit P.wk (introNames n Q).wk

end SSA.BaseObservations.Vector
