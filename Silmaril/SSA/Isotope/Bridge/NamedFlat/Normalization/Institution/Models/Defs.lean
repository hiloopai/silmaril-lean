module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.Institution.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.Record.Defs

/-! # Typed primitive models and the common open interface -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Normalization.Institution

open CategoryTheory
open LambdaSSA.Semantics
open Interaction.Typed (AtomValues typeModel)
open Interaction.Typed.Ordered
open LetIter.ProofRelevant.Semantics (InstructionModel)
open Silmaril.Isotope.Semantics (encodeValue)

universe u v
variable {κ : Type (u + 1)} [AtomValues κ] {m : Type (u + 1) → Type (u + 1)} [Monad m]
  {P Q : FlatInstitution.Signature.{u, v} κ}
attribute [local instance] typeModel
local notation "C" => AtomValues.carrier (κ := κ)

/-- A primitive admits a typed implementation, pure for a bottom effect.
Off-profile inputs are unconstrained. -/
def Realizes (raw : Value (Atoms κ) → m (Value (Atoms κ))) (A B : Ty κ) (effect : Bool) : Prop :=
  ∃ k : Ty.denote C A → m (Ty.denote C B),
    (∀ x, raw (encodeValue C A x) = (k x >>= fun y => pure (encodeValue C B y))) ∧
    (effect = ⊥ → ∃ g : Ty.denote C A → Ty.denote C B, ∀ x, k x = pure (g x))

/-- A model records raw primitives and their realizability. Typed
implementations yielding the same primitives are identified. -/
structure Model (m : Type (u + 1) → Type (u + 1)) [Monad m] (P : FlatInstitution.Signature.{u, v} κ) where
  raw : Erasure.Primitive m P.Instr (Atoms κ)
  realizes : ∀ f, Realizes (raw f) (instrSrc f) (instrTrg f) (instrEff f)

/-- Supply an ordinary typed interpretation and its primitive encoding law. -/
def Model.ofCompatible (M : InstructionModel P.Instr (Ty κ) Bool m)
    (raw : Erasure.Primitive m P.Instr (Atoms κ)) (h : Compatible M raw) : Model m P :=
  ⟨raw, fun f => ⟨M.denote f, h f, fun hf => ⟨M.denotePure f hf, M.denote_pure f hf⟩⟩⟩

/-- Every Isotope instruction model participates, without a separate
erased interpretation supplied by the caller. -/
noncomputable def Model.ofTyped (zero : Failure m) (M : InstructionModel P.Instr (Ty κ) Bool m) :
    Model m P :=
  .ofCompatible M (extendPrimitives zero M) (extendPrimitives_compatible zero M)

/-- Choose only primitive implementations. Region denotation uses Isotope's
categorical interpretation and is independent of this choice. -/
@[instance_reducible] noncomputable def Model.instructions (M : Model m P) :
    InstructionModel P.Instr (Ty κ) Bool m where
  denote f := (M.realizes f).choose
  denotePure f hf := ((M.realizes f).choose_spec.2 hf).choose
  denote_pure f hf := ((M.realizes f).choose_spec.2 hf).choose_spec

theorem Model.compatible (M : Model m P) : Compatible M.instructions M.raw :=
  fun f => (M.realizes f).choose_spec.1

/-- Turn a typed open environment into the entry record used by the named bridge. -/
def toRecord : {n : Nat} → (β : BoundCtx (Ty κ) n) → Monadic.Env β.toList → Entry.Record.Input β
  | _, .nil, _ => PUnit.unit
  | _, .snoc β _, ρ => (toRecord β ρ.1, ρ.2)

end Silmaril.Isotope.Bridge.NamedFlat.Normalization.Institution
