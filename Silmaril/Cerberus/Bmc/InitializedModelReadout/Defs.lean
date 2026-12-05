module

public import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Defs
public import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Defs
public import Silmaril.Cerberus.Bmc.InitializedReport.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedModelReadout

open Core CoreAdapter CoreVariadic Preexec PreexecCat Core.Dynamics
open InitializedGuardReadout (ReadCells ordinaryIds sequenceEnv)
open DirectScalarCandidate (sequenceSites BoundOperand bindResult)

variable {σ a : Type} {param : ScalarParamInit.Parameter} {input : ScalarParamInit.ScalarInputs param}
  {keys : CoreDirectData.InputKeys} {e : E Codec.wireModel a}

/-- Match the actual left and right action paths against the exact finite
copy table, not against `po` or a selected RF edge. -/
def pairAt (p : InitializedCandidate.Profile σ param input keys e) (q : Path) :
    Option (Vertex p.metadata.preexec × Vertex p.metadata.preexec) :=
  p.table.pairs.find? fun pair =>
    actionId p.metadata.preexec pair.1 == pathId (child q 0) &&
      actionId p.metadata.preexec pair.2 == pathId (child q 1)

/-- Pause at missing, inactive, or mismatching cells. Nothing is read from a
default integer, and the load and copy destination are separate vertices. -/
def cells (p : InitializedCandidate.Profile σ param input keys e)
    (active : Vertex p.metadata.preexec → Bool) (values : ScalarValues (ids p.metadata.preexec).length) : ReadCells :=
  fun q => do
    let (l, r) ← pairAt p q
    if active l && active r then
      let z ← values.readResult l
      if values.storePayload r == some z then some z else none
    else none

/-- Agreement at the actual source site, with the selected decoded RF kept
separate from the motif copy. The RHS runs in the environment obtained by
matching the very integer used by the partial readout. -/
def MotifsAgree (p : InitializedCandidate.Profile σ param input keys e) (v : σ)
    (active : Vertex p.metadata.preexec → Bool) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) : Prop :=
  ∀ q pann s x y, (q, .mk pann (.base (some s, .loaded .integer)), x, y) ∈ sequenceSites [] e →
    pathId (child q 1) ∈ ordinaryIds p v →
    ∃ (l r : Vertex p.metadata.preexec) (z : Int), pairAt p q = some (l, r) ∧ (l, r) ∈ p.table.pairs ∧
      actionId p.metadata.preexec l = pathId (child q 0) ∧ actionId p.metadata.preexec r = pathId (child q 1) ∧
      active l = true ∧ active r = true ∧ values.readResult l = some z ∧ values.storePayload r = some z ∧
      cells p active values q = some z ∧ (w.rf l = p.init → z = input.specifiedInteger) ∧
      ∃ act, (child q 1, act) ∈ occurrences (child q 1) y ∧
        ∀ file env, sequenceEnv (cells p active values) q env (.mk pann (.base (some s, .loaded .integer))) =
            bindResult (.mk pann (.base (some s, .loaded .integer))) z env ∧
          BoundOperand (.mk pann (.base (some s, .loaded .integer))) file env act z

end Silmaril.Cerberus.Bmc.InitializedModelReadout
