module

public import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Trace.Defs
public import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Defs
public import Silmaril.Cerberus.Bmc.InitializedReport.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedModelReadout

open Core CoreAdapter CoreVariadic Preexec PreexecCat Core.Dynamics
open InitializedGuardReadout (ReadCells Visit ordinaryIds sequenceEnv)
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

/-- The selected source pair and its decoded value, in the same trace that
binds the observed load result before visiting the store. No memory event
or effectful evaluation is asserted. -/
structure MotifOperands (p : InitializedCandidate.Profile σ param input keys e)
    (active : Vertex p.metadata.preexec → Bool) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (file : Program) (rows : List (Visit a))
    (q : Path) (pat : Pattern Sym) (x y : E Codec.wireModel a) where
  readVertex : Vertex p.metadata.preexec
  writeVertex : Vertex p.metadata.preexec
  load : Visit a
  store : Visit a
  integer : Int
  pair_eq : pairAt p q = some (readVertex, writeVertex)
  pair_mem : (readVertex, writeVertex) ∈ p.table.pairs
  load_path : load.1.1 = child q 0
  store_path : store.1.1 = child q 1
  load_source : ∃ ann, x = .mk ann (.action load.1.2)
  store_source : ∃ ann, y = .mk ann (.action store.1.2)
  load_mem : load ∈ rows
  store_mem : store ∈ rows
  read_id : actionId p.metadata.preexec readVertex = pathId (child q 0)
  write_id : actionId p.metadata.preexec writeVertex = pathId (child q 1)
  vertices_unique : ∀ i j, actionId p.metadata.preexec i = pathId (child q 0) →
    actionId p.metadata.preexec j = pathId (child q 1) → i = readVertex ∧ j = writeVertex
  load_unique : ∀ row ∈ rows, pathId row.1.1 = pathId (child q 0) → row = load
  store_unique : ∀ row ∈ rows, pathId row.1.1 = pathId (child q 1) → row = store
  read_active : active readVertex = true
  write_active : active writeVertex = true
  read_eq : values.readResult readVertex = some integer
  write_eq : values.storePayload writeVertex = some integer
  cell_eq : cells p active values q = some integer
  bind_eq : bindResult pat integer load.2 = some store.2
  evaluates : ∃ rhs, CoreStoreValue.operand store.1.2 = some rhs ∧
    (∀ depth, evalUpdate ∅ (depth + 1) file rhs store.2 = .ok (DirectScalarCandidate.specifiedInt integer)) ∧
    CoreStoreValue.evaluate file store.2 store.1.2 = some integer
  from_init : w.rf readVertex = p.init → integer = input.specifiedInteger

end Silmaril.Cerberus.Bmc.InitializedModelReadout
