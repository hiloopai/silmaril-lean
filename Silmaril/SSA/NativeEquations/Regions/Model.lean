module

public import Silmaril.SSA.Isotope.LambdaSSA.Complete.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Thms
import Silmaril.Proofs.SSA.NativeEquations.RegionModel

/-! # Native complete equations preserve compatible erased Kleisli execution -/

public section

namespace SSA.NativeEquations

open Silmaril Silmaril.Elgot Silmaril.Isotope
open LambdaSSA LambdaSSA.Semantics
open LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel EncodesEnv)
open LetIter.ProofRelevant.Semantics (InstructionModel)
open Silmaril.Isotope.Semantics (encodeValue)

attribute [local instance] typeModel

variable {κ Φ : Type} [AtomValues κ] [HasTy Φ (Silmaril.Ty κ)] [HasEff Φ Bool]
    {m : Type → Type} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
    [InstructionModel Φ (Silmaril.Ty κ) Bool m]

local notation "V" => AtomValues.carrier (κ := κ)

/-- Any matching typed Kleisli and raw primitive interpretations over free codes
give an invariant of the complete native relation, even for recursive CFGs. -/
theorem complete_erasure
    (raw : Erasure.Primitive m Φ (Sigma V)) (badTerm : m (Value (Sigma V)))
    (badRegion : m (Interaction.Transfer (Sigma V)))
    (compat : ∀ f (x : Silmaril.Ty.denote V (instrSrc f)), raw f (encodeValue V _ x) =
      (InstructionModel.denote (τ := Silmaril.Ty κ) (ε := Bool) (m := m) f x >>= fun y =>
        pure (encodeValue V _ y)))
    {Γ L : List (Silmaril.Ty κ)} {r s : Region Φ}
    (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) (h : Complete.Eqv Γ r s L)
    (ρ : Monadic.Env Γ) (env : Env (Sigma V)) (he : EncodesEnv ρ env) :
    Erasure.region badTerm badRegion raw env r = Erasure.region badTerm badRegion raw env s :=
  Proofs.complete_erasure raw badTerm badRegion compat hr hs h ρ env he

end SSA.NativeEquations
