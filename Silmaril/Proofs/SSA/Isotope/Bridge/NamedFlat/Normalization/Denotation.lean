module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Defs

/-! # Faithfulness of the open input and exit coordinates -/

public section

namespace Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization

open CategoryTheory
open Silmaril.Elgot (Iterate LawfulElgotMonad)
open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat.Normalization
open LambdaSSA (VCtx LCtx)
open LambdaSSA.Semantics
open Interaction.Typed (AtomValues typeModel encodeLabel)
open LetIter.ProofRelevant.Semantics (InstructionModel)
open Silmaril.Isotope.Semantics (encodeValue_injective)

universe u v
variable {κ : Type u} [AtomValues κ]
attribute [local instance] typeModel
local notation "C" => AtomValues.carrier (κ := κ)
local notation "T" => Categorical.ofMonadicTypeModel (τ := Ty κ)

private theorem input_surjective (Γ : VCtx (Ty κ)) :
    Function.Surjective (Agreement.envToCategorical (Γ := Γ)) := by
  induction Γ with
  | nil => exact fun _ => ⟨PUnit.unit, rfl⟩
  | cons A Γ ih =>
    rintro ⟨xs, x⟩
    obtain ⟨ρ, rfl⟩ := ih xs
    exact ⟨(ρ, x), rfl⟩

theorem label_injective (L : LCtx (Ty κ)) : Function.Injective (encodeLabel L) := by
  refine Function.Injective.comp (g := Interaction.Typed.encodeSigma L) ?_ (Monadic.LabelValue.sigmaEquiv L).injective
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have same : i = j := Fin.ext (congrArg Prod.fst h)
  subst j
  have sameValue : x = y := encodeValue_injective C _ (congrArg Prod.snd h)
  rw [sameValue]

variable {m : Type u → Type u} [Monad m] [LawfulMonad m]

/-- Decode off-image elements to the first computation. This also works
when the exit type is empty. -/
private theorem encode_injective {A B : Type u} (f : A → B) (hf : Function.Injective f)
    (x y : m A) (h : (x >>= fun a => pure (f a)) = (y >>= fun a => pure (f a))) : x = y := by
  let decode := Function.extend f (pure (f := m)) (fun _ => x)
  have retract (a : A) : decode (f a) = pure a := hf.extend_apply _ _ a
  simpa only [bind_assoc, pure_bind, retract, bind_pure] using congrArg (· >>= decode) h

variable [Iterate m] [LawfulElgotMonad m] {F : Type v} [HasTy F (Ty κ)] [HasEff F Bool]
  {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r r' : LambdaSSA.Region F}

theorem arrow_eq_iff (M N : InstructionModel F (Ty κ) Bool m)
    (h : LambdaSSA.Region.HasType Γ r L) (h' : LambdaSSA.Region.HasType Γ r' L) :
    arrow M h = arrow N h' ↔ ∀ ρ, denoteAt M h ρ = denoteAt N h' ρ := by
  constructor
  · intro eq ρ
    rw [denoteAt, denoteAt, eq]
  · intro eq
    apply Kleisli.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨ρ, rfl⟩ := input_surjective Γ x
    exact encode_injective (m := m) _ ((label_injective L).comp
      (Monadic.LabelValue.categoricalEquiv L).symm.injective) _ _ (eq ρ)

end Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization
