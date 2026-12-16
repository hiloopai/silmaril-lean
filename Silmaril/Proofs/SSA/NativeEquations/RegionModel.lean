module

public import Silmaril.SSA.Isotope.LambdaSSA.Complete.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Thms

/-! # Native complete equations preserve compatible erased Kleisli execution -/

public section

namespace SSA.NativeEquations.Proofs

open Silmaril Silmaril.Elgot Silmaril.Isotope
open LambdaSSA LambdaSSA.Semantics
open LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel EncodesEnv)
open LetIter.ProofRelevant.Semantics (InstructionModel)
open LetIter.ProofRelevant.Semantics.Categorical (typeJ)
open Silmaril.Isotope.Semantics (encodeValue)

attribute [local instance] typeModel

variable {κ Φ : Type} [AtomValues κ] [HasTy Φ (Silmaril.Ty κ)] [HasEff Φ Bool]
    {m : Type → Type} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
    [InstructionModel Φ (Silmaril.Ty κ) Bool m]

local notation "V" => AtomValues.carrier (κ := κ)

theorem complete_erasure
    (raw : Erasure.Primitive m Φ (Sigma V)) (badTerm : m (Value (Sigma V)))
    (badRegion : m (Interaction.Transfer (Sigma V)))
    (compat : ∀ f (x : Silmaril.Ty.denote V (instrSrc f)), raw f (encodeValue V _ x) =
      (InstructionModel.denote (τ := Silmaril.Ty κ) (ε := Bool) (m := m) f x >>= fun y =>
        pure (encodeValue V _ y)))
    {Γ L : List (Silmaril.Ty κ)} {r s : Region Φ}
    (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) (h : Complete.Eqv Γ r s L)
    (ρ : Monadic.Env Γ) (env : Env (Sigma V)) (he : EncodesEnv ρ env) :
    Erasure.region badTerm badRegion raw env r = Erasure.region badTerm badRegion raw env s := by
  let := Categorical.ofMonadicInstructionModel (τ := Silmaril.Ty κ) (Φ := Φ) (ε := Bool) (m := m)
  let := Erasure.regionTypingCoherent raw badTerm badRegion compat
  have hv := Complete.valid_of_eqv h hr hs (typeJ (m := m))
    (Categorical.ofMonadicTypeModel (τ := Silmaril.Ty κ)) (fun _ _ => ⟨rfl, rfl⟩)
  have e₁ := Erasure.denoteRegion_encoded raw badTerm badRegion compat hr ρ env he
  have e₂ := Erasure.denoteRegion_encoded raw badTerm badRegion compat hs ρ env he
  dsimp only at e₁ e₂
  rw [← e₁, ← e₂, hv]

end SSA.NativeEquations.Proofs
