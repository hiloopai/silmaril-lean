module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.Models.Defs

public section

namespace Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution

open CategoryTheory Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat
open Silmaril.Isotope.Bridge.NamedFlat.Normalization.Institution
open LambdaSSA.Semantics
open Interaction.Typed (AtomValues typeModel EncodesEnv)
open Interaction.Typed.Ordered.FlatInstitution (Signature)

universe u v
variable {κ : Type (u + 1)} [AtomValues κ] {m : Type (u + 1) → Type (u + 1)} [Monad m]
  {P Q : Interaction.Typed.Ordered.FlatInstitution.Signature.{u, v} κ}
attribute [local instance] typeModel

theorem realizes_reduct (g : P ⟶ Q) (M : Model m Q) (f : P.Instr) :
    Realizes (M.raw (g.toSignatureMap.instr f)) (instrSrc f) (instrTrg f) (instrEff f) := by
  have h := M.realizes (g.toSignatureMap.instr f)
  rw [g.toSignatureMap.source, g.toSignatureMap.target, g.types] at h
  obtain ⟨k, compat, bottom⟩ := h
  exact ⟨k, compat, fun pure =>
    bottom ((g.toSignatureMap.effect f).trans ((congrArg g.toSignatureMap.eff pure).trans g.bottom))⟩

theorem record_encodes {n : Nat} (β : BoundCtx (Ty κ) n) (ρ : Monadic.Env β.toList) :
    EncodesEnv ρ (Entry.inputEnv β (toRecord β ρ)) := by
  induction β with
  | nil =>
    intro i A hit
    simp [BoundCtx.toList, LambdaSSA.At] at hit
  | snoc β A ih =>
    intro i B hit
    cases i with
    | zero =>
      have eq : A = B := Option.some.inj hit
      subst B
      rfl
    | succ i => exact ih ρ.1 i B hit

end Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution
