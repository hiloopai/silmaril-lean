module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.TraceAdequacy.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.Thms

/-! # Observations over Isotope's typed entry interface -/

@[expose] public section
namespace Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy

open Silmaril.Elgot Silmaril.Semantics.NondeterministicTrace Normalization Normalization.Institution
open LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel)
open LambdaSSA.Semantics.Interaction.Typed.Ordered

universe u
variable {κ V K W : Type (u + 1)} [DecidableEq V] [DecidableEq K] [AtomValues κ] [Monoid W]
  {I : Entry.Interface κ V K} {P : FlatInstitution.Signature.{u, u + 1} κ}
  {M : Type (u + 1) → Type (u + 1)} [Monad M] [Iterate M]
attribute [local instance] typeModel

/-- The source at a typed input, interpreted by the primitive machine. -/
def sourcePaths (E : TraceView M W) (zero : Failure M) (a : Entry.RTL P I)
    (m : Institution.Model M P) (ρ : Input I) : E.Observations (Result κ) :=
  namedPaths E zero m.raw a.source I.exits (Entry.store I.names I.context (toRecord I.context ρ))

/-- The same interface, interpreted by least simultaneous block solutions. -/
def sourceLeast (E : TraceView M W) (zero : Failure M) (a : Entry.RTL P I)
    (m : Institution.Model M P) (ρ : Input I) : E.Observations (Result κ) :=
  namedLeast E zero m.raw a.source I.exits (Entry.store I.names I.context (toRecord I.context ρ))

variable (W)

/-- For writer powersets these observations are themselves computations.
Construct them from path membership, without invoking iteration. -/
def sourceOp (a : Entry.RTL P I) : Observation (Finite W) I P :=
  fun m ρ => Finite.ofOutcomes (sourcePaths (TraceView.finite W) (logFailure W) a m ρ .unit)

/-- The positional relation is defined on every typed table. -/
def targetOp (t : EntryInstitution.Table P I.context I.external) : Observation (Finite W) I P :=
  fun m ρ => positional m.raw (Entry.inputEnv I.context (toRecord I.context ρ)) t.code.erase

end Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy
