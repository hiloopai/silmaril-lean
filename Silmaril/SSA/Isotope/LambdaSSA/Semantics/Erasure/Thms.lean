module

public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Typed.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Semantics.ITree.TypedCoherence
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Semantics.ITree.TypedRegion

/-! # Exact region coherence from erased execution -/

public section

universe v q

namespace Silmaril.Isotope.LambdaSSA.Semantics.Erasure

open Silmaril.Elgot
open Interaction (Transfer)
open Interaction.Typed (AtomValues typeModel)
open Isotope.Semantics (encodeValue)
open LetIter.ProofRelevant.Semantics (InstructionModel)
open LetIter.ProofRelevant.Semantics.Categorical (typeJ)

variable {κ : Type v} [AtomValues κ] {Φ : Type q} [HasTy Φ (Ty κ)] [HasEff Φ Bool]
  {m : Type v → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

attribute [local instance] typeModel

local notation "V" => AtomValues.carrier (κ := κ)

variable [InstructionModel Φ (Ty κ) Bool m]

/-- Every exact structural region witness agrees after erasing intermediate
types, including the arbitrary internal label types of cyclic dispatchers.
Injectivity at the fixed outward interface gives equality of the arrows. -/
theorem regionTypingCoherent
    (raw : Primitive m Φ (Sigma V)) (badTerm : m (Value (Sigma V))) (badRegion : m (Transfer (Sigma V)))
    (compat : ∀ f (x : Ty.denote V (instrSrc f)), raw f (encodeValue V _ x) =
      (InstructionModel.denote (τ := Ty κ) (ε := Bool) (m := m) f x >>= fun y => pure (encodeValue V _ y))) :
    letI := Categorical.ofMonadicInstructionModel (τ := Ty κ) (Φ := Φ) (ε := Bool) (m := m)
    Categorical.RegionTypingCoherent (Φ := Φ) (typeJ (m := m)) (Categorical.ofMonadicTypeModel (τ := Ty κ)) :=
  Proofs.SSA.Isotope.LambdaSSA.Interaction.Typed.coherence_of_erasure raw badTerm badRegion compat

/-- Evaluating the actual categorical arrow at an encoded environment
agrees with erased execution. The result records the position and payload
of the typed outward exit. -/
theorem denoteRegion_encoded
    (raw : Primitive m Φ (Sigma V)) (badTerm : m (Value (Sigma V))) (badRegion : m (Transfer (Sigma V)))
    (compat : ∀ f (x : Ty.denote V (instrSrc f)), raw f (encodeValue V _ x) =
      (InstructionModel.denote (τ := Ty κ) (ε := Bool) (m := m) f x >>= fun y => pure (encodeValue V _ y)))
    {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r : Region Φ} (hr : Region.HasType Γ r L)
    (ρ : Monadic.Env Γ) (env : Env (Sigma V)) (encodes : Interaction.Typed.EncodesEnv ρ env) :
    letI := Categorical.ofMonadicInstructionModel (τ := Ty κ) (Φ := Φ) (ε := Bool) (m := m)
    let T := Categorical.ofMonadicTypeModel (τ := Ty κ)
    ((show m (Categorical.labelObj T L) from
        (Categorical.denoteRegion (typeJ (m := m)) T hr).of (Agreement.envToCategorical ρ)) >>=
      fun x => pure (Interaction.Typed.encodeLabel L ((Monadic.LabelValue.categoricalEquiv L).symm x))) =
      region badTerm badRegion raw env r := by
  let := Categorical.ofMonadicInstructionModel (τ := Ty κ) (Φ := Φ) (ε := Bool) (m := m)
  exact Proofs.SSA.Isotope.LambdaSSA.Interaction.Typed.regionDenotes_erased raw badTerm badRegion compat
    (Categorical.denoteRegion_spec (typeJ (m := m)) _ hr) ρ env encodes

end Silmaril.Isotope.LambdaSSA.Semantics.Erasure
