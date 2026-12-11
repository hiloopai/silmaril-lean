module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Erasure.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Thms

/-! # Open cyclic normalization at a typed Kleisli interface -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Normalization

open Silmaril.SSA.LambdaRTL
open Silmaril.Elgot (Iterate LawfulElgotMonad)
open LambdaSSA (VCtx LCtx)
open LambdaSSA.Semantics
open Interaction.Typed (AtomValues typeModel encodeLabel)
open LetIter.ProofRelevant.Semantics (InstructionModel)
open LetIter.ProofRelevant.Semantics.Categorical (typeJ)
open Silmaril.Isotope.Semantics (encodeValue)

universe u v

/-- A shape error stops execution. The model decides whether this is
distinguishable from divergence. -/
structure Failure (m : Type u → Type u) [Monad m] where
  bad : {A : Type u} → m A
  bind_eq : ∀ {A B : Type u} (k : A → m B), (bad >>= k) = bad

variable {m : Type u → Type u} [Monad m] [Iterate m]
  {V K α : Type u} [DecidableEq V] [DecidableEq K] {F : Type v}

/-- Observe the first external slot and payload, discarding the final register store. -/
def rtlRun (zero : Failure m) (raw : Erasure.Primitive m F α) (g : CFG V K F)
    (exits : List K) (store : V → Value α) : m (Interaction.Transfer α) :=
  CFG.Cyclic.run (erasureModel raw zero.bad) g store >>= fun p => pure (treeExitNumber exits (obs p))

/-- Lexical execution of a named table in the same external coordinates. -/
def ssaRun (zero : Failure m) (raw : Erasure.Primitive m F α) (g : CFG V K F)
    (exits : List K) (store : V → Value α) : m (Interaction.Transfer α) :=
  CFG.Cyclic.runSSA (erasureModel raw zero.bad) g store >>= fun p => pure (treeExitNumber exits p)

/-- Independent simultaneous block equations, in the universe of the
recursive calls. Apply the same external observation as for execution. -/
def rtlBlocks {F : Type u} (zero : Failure m) (raw : Erasure.Primitive m F α) (g : CFG V K F)
    (exits : List K) (store : V → Value α) : m (Interaction.Transfer α) :=
  CFG.Cyclic.Adequacy.denoteRTL (erasureModel raw zero.bad) g store >>= fun p =>
    pure (treeExitNumber exits (obs p))

def namedBlocks {F : Type u} (zero : Failure m) (raw : Erasure.Primitive m F α) (g : CFG V K F)
    (exits : List K) (store : V → Value α) : m (Interaction.Transfer α) :=
  CFG.Cyclic.Adequacy.denoteSSA (erasureModel raw zero.bad) g store >>= fun p =>
    pure (treeExitNumber exits p)

/-- Erased atomic values retain their sort. -/
abbrev Atoms (κ : Type u) [AtomValues κ] := Sigma (AtomValues.carrier (κ := κ))

variable {κ : Type u} [AtomValues κ] [HasTy F (Ty κ)] [HasEff F Bool]
attribute [local instance] typeModel
local notation "C" => AtomValues.carrier (κ := κ)
local notation "T" => Categorical.ofMonadicTypeModel (τ := Ty κ)

/-- Agreement is required only on well-typed primitive calls. -/
def Compatible (M : InstructionModel F (Ty κ) Bool m) (raw : Erasure.Primitive m F (Sigma C)) : Prop :=
  ∀ f (x : Ty.denote C (instrSrc f)), raw f (encodeValue C _ x) =
    (M.denote f x >>= fun y => pure (encodeValue C _ y))

/-- Extend a typed implementation by failure outside the encoding of its
source type. Thus every typed implementation has a compatible raw one. -/
noncomputable def extendPrimitives (zero : Failure m) (M : InstructionModel F (Ty κ) Bool m) :
    Erasure.Primitive m F (Atoms κ) :=
  fun f => Function.extend (encodeValue C (instrSrc f))
    (fun x => M.denote f x >>= fun y => pure (encodeValue C (instrTrg f) y)) (fun _ => zero.bad)

variable [LawfulMonad m] [LawfulElgotMonad m]
  {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r : LambdaSSA.Region F}

/-- The existing categorical arrow of the region itself, with open inputs
and ordered exits. No translation back to named syntax is used. -/
noncomputable def arrow (M : InstructionModel F (Ty κ) Bool m) (hr : LambdaSSA.Region.HasType Γ r L) :=
  letI := M
  letI := Categorical.ofMonadicInstructionModel (τ := Ty κ) (Φ := F) (ε := Bool) (m := m)
  Categorical.denoteRegion (typeJ (m := m)) T hr

/-- Apply the arrow to a typed environment and encode its dependent exit. -/
noncomputable def denoteAt (M : InstructionModel F (Ty κ) Bool m)
    (hr : LambdaSSA.Region.HasType Γ r L) (ρ : Monadic.Env Γ) : m (Interaction.Transfer (Sigma C)) :=
  (show m (Categorical.labelObj T L) from (arrow M hr).of (Agreement.envToCategorical ρ)) >>=
    fun x => pure (encodeLabel L ((Monadic.LabelValue.categoricalEquiv L).symm x))

end Silmaril.Isotope.Bridge.NamedFlat.Normalization
