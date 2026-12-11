module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.Models.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.Models

/-! # Model reducts along the existing flat signature maps -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Normalization.Institution

open CategoryTheory
open LambdaSSA.Semantics
open Interaction.Typed (AtomValues typeModel EncodesEnv)
open Interaction.Typed.Ordered

universe u v
variable {κ : Type (u + 1)} [AtomValues κ] {m : Type (u + 1) → Type (u + 1)} [Monad m]
  {P Q S : FlatInstitution.Signature.{u, v} κ}
attribute [local instance] typeModel

theorem record_encodes {n : Nat} (β : BoundCtx (Ty κ) n) (ρ : Monadic.Env β.toList) :
    EncodesEnv ρ (Entry.inputEnv β (toRecord β ρ)) :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.record_encodes β ρ

theorem Model.realizes_reduct (g : P ⟶ Q) (M : Model m Q) (f : P.Instr) :
    Realizes (M.raw (g.toSignatureMap.instr f)) (instrSrc f) (instrTrg f) (instrEff f) :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.realizes_reduct g M f

def reduct (g : P ⟶ Q) (M : Model m Q) : Model m P :=
  ⟨M.raw ∘ g.toSignatureMap.instr, M.realizes_reduct g⟩

@[simp] theorem reduct_id (M : Model m P) : reduct (𝟙 P) M = M := rfl

theorem reduct_comp (f : P ⟶ Q) (g : Q ⟶ S) (M : Model m S) :
    reduct (f ≫ g) M = reduct f (reduct g M) := rfl

/-- The existing compatible weak-tree models specialize the construction. -/
def ofTree {Events : Type u → Type u} (M : Interaction.Typed.Ordered.Model (κ := κ) Events P.Instr) :
    Model (Interaction.Typed.ModelTree Events) P :=
  .ofCompatible M.instructions M.raw M.compatible

noncomputable def treeFailure (Events : Type u → Type u) : Failure (Interaction.Typed.ModelTree Events) :=
  ⟨Silmaril.Elgot.ITree.diverge, Silmaril.Elgot.ITree.diverge_bind⟩

end Silmaril.Isotope.Bridge.NamedFlat.Normalization.Institution
