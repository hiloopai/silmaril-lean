module

public import Silmaril.Cerberus.Bmc.InitializedCandidate.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedPointers

open Core Preexec PreexecCat CoreVariadic

/-- Evaluated fields of the pinned PNVI object-pointer constructor. This is
not a wire pointer, memory-model value, or pointer validity judgment. -/
structure ObjectFields where
  provenance : Int
  address : SameLoc.Address
  deriving DecidableEq

inductive EvaluatedBinding where
  | objectPointer (fields : ObjectFields)
  | other
  deriving DecidableEq

/-- A supplied snapshot of evaluated symbol bindings, keyed by symbol identity
rather than display name. `none` is missing, `other` is not an object pointer. -/
abbrev Snapshot := (Digest × Nat) → Option EvaluatedBinding

/-- Observations of the target's plain signed `int`, not derived ABI facts. -/
structure TargetInt where
  bytes : Nat
  positive : 0 < bytes
  lo : Int
  hi : Int
  ordered : lo ≤ hi

inductive AddressOperand where
  | load (pointer : Sym)
  | store (pointer : Sym)
  | fence

/-- Keep only the existing plain signed-int symbol address shapes, and fences.
This is an address projection, not a store-operand or Core body checker. -/
def operand {M : MemoryModel} {a : Type} (act : PolarizedAction M a BaseType Sym) : Option AddressOperand :=
  match act with
  | .mk _ (.mk _ _ (.fence _)) => some .fence
  | act =>
    let e : E M a := .mk [] (.action act)
    match CoreDirectData.loadShape e, CoreDirectData.storeShape e with
    | some (.int, ptr), _ => some (.load ptr)
    | _, some (.int, ptr, _) => some (.store ptr)
    | _, _ => none

inductive Cell where
  | memory (fields : ObjectFields)
  | fence

def resolve (env : Snapshot) : AddressOperand → Option Cell
  | .fence => some .fence
  | .load ptr | .store ptr =>
    match env ptr.key with
    | some (.objectPointer fields) => some (.memory fields)
    | _ => none

def Cell.addressSpan (t : TargetInt) (fallback : SameLoc.Span) : Cell → SameLoc.Span
  | .fence => fallback
  | .memory fields => ⟨fields.address, ⟨fields.address.index + ((t.bytes : Int) - 1)⟩⟩

def Cell.site (t : TargetInt) : Cell → Option ScalarRfSmt.Site
  | .fence => none
  | .memory fields => some ⟨.int, fields.address.index, t.lo, t.hi⟩

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}

def initializerFields (row : ScalarParamInit.Row) : ObjectFields := ⟨(row.pointer.1 : Int), row.pointer.2⟩

def atVertex (p : InitializedCandidate.Profile σ param input keys e) (env : Snapshot)
    (i : Vertex p.body.metadata.preexec) : Option Cell := do
  let o ← (occurrences [] e)[i.val]?
  let op ← operand o.2
  resolve env op

/-- The snapshot must satisfy the full parameter constructor equation. Body
cells come from source occurrences, even when their guards will be false. -/
structure Projection (p : InitializedCandidate.Profile σ param input keys e) (env : Snapshot) (t : TargetInt) where
  parameter_eq : env param.binder.key = some (.objectPointer (initializerFields p.row))
  size_eq : t.bytes = p.row.input.byteSize
  cells : Vertex p.body.metadata.preexec → Cell
  exact : ∀ i, atVertex p env i = some (cells i)

def project (p : InitializedCandidate.Profile σ param input keys e) (env : Snapshot) (t : TargetInt) :
    Option (Projection p env t) :=
  if h : env param.binder.key = some (.objectPointer (initializerFields p.row)) ∧ t.bytes = p.row.input.byteSize then
    if hc : (Cat.vertices (ids p.body.metadata.preexec).length).all (fun i => (atVertex p env i).isSome) = true then
      let present := fun i => List.all_eq_true.mp hc i (List.mem_ofFn.mpr ⟨i, rfl⟩)
      some ⟨h.1, h.2, fun i => (atVertex p env i).get (present i), fun i =>
        (Option.some_get (present i)).symm⟩
    else none
  else none

/-- The remaining witness observations. The pointer projection does not
supply ordinary thread tags or unspecified-source flags. -/
structure WitnessInputs (p : InitializedCandidate.Profile σ param input keys e) where
  thread : Vertex p.body.metadata.preexec → Nat
  wholeWriteUnspecified : Vertex p.body.metadata.preexec → Bool
  indexedWriteUnspecified : Vertex p.body.metadata.preexec → Vertex p.body.metadata.preexec → Bool

def Projection.inputs {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}
    (c : Projection p env t) (obs : WitnessInputs p) : InitializedCandidate.Inputs p :=
  ⟨fun i => (c.cells i).addressSpan t p.row.span, fun i => (c.cells i).site t, t.lo, t.hi,
    obs.thread, obs.wholeWriteUnspecified, obs.indexedWriteUnspecified⟩

/-- Supply checked projected observations to the existing initialized script.
The fence placeholder is unused by the span equations and has no scalar site. -/
def Projection.script {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}
    (c : Projection p env t) (v : σ) (obs : WitnessInputs p) : Option Silmaril.Logic.Smt.Script :=
  p.script v (c.inputs obs)

end Silmaril.Cerberus.Bmc.InitializedPointers
