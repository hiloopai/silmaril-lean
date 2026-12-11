module

public import Discharged
public import NativeBranches

/-! # Recover one typed consumer for every proposition in the pinned readback -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
open Shallow NativeFields MaybeClaims.Whole
attribute [local irreducible] linked
noncomputable section

abbrev client := linked target selected
abbrev world := client.development.world

def orderInputs : Order.Inputs world := (observations client inspected).2.2.1.choose
def optionInputs : Options.Inputs world := (observations client inspected).2.2.2.choose

variable {xs : Fields}

def consumer {F : Core.Fragment} (T : ClaimTable world F) {path : Elaboration.Key}
    (h : T.accepts (d := client) path xs) :
    Σ q : NamedClaim client.development (claimKey path xs), T.Observation q xs :=
  let ok := T.accepts_observation h
  ⟨ok.choose, (T.observe? ok.choose xs).get ok.choose_spec⟩

def boolClaim (hit : xs ∈ booleans) :=
  consumer (Boolean.reader client) ((observations client inspected).2.1 xs hit)

def orderClaim (hit : xs ∈ ordering) :=
  consumer (Order.reader client orderInputs) ((observations client inspected).2.2.1.choose_spec.2 xs hit)

def optionClaim (hit : xs ∈ options) :=
  consumer (Options.reader client optionInputs) ((observations client inspected).2.2.2.choose_spec.2 xs hit)

theorem holds {k} (q : NamedClaim client.development k) : q.Holds :=
  ground client inspected _ (List.mem_of_find?_eq_some q.found)

end
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
