module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.TraceAdequacy.Institution.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples.Defs
public import Mathlib.Algebra.FreeMonoid.Basic

/-! # Ordered replies to a nondeterministic poll on an admitted cyclic graph -/

@[expose] public section
namespace Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy.Examples

open Normalization Normalization.Examples Normalization.Institution
open Silmaril.Semantics.NondeterministicTrace
open LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel)
open Silmaril.Isotope.Semantics (encodeValue)

attribute [local instance] typeModel

abbrev Log := FreeMonoid Name
def back : Log := FreeMonoid.of ⟨true⟩
def stop : Log := FreeMonoid.of ⟨false⟩

/-- The right reply writes the bit and takes the back edge. The left
reply returns the current bit. Each emits a different letter. -/
def pollReplies : Finite Log (Ty.denote (AtomValues.carrier (κ := Sorts)) reply) :=
  Finite.ofOutcomes {(.inr (.inr .unit), back), (.inl .unit, stop)}

def logger : Institution.Model (Finite Log) sig where
  raw _ _ := pollReplies >>= fun x => pure (encodeValue (AtomValues.carrier (κ := Sorts)) reply x)
  realizes _ := ⟨fun _ => pollReplies, fun _ => rfl, fun h => Bool.noConfusion h⟩

/-- Logs in the finite behavior of the normalized loop. -/
def word : Nat → Log
  | 0 => stop
  | n + 1 => back * word n

def result : Nat → Result Sorts
  | 0 => (0, .inl .unit)
  | _ + 1 => (0, .inr .unit)

end Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy.Examples
