module

public import Silmaril.Cerberus.Bmc.InitializedThreads.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedReport

open Core Preexec PreexecCat CoreVariadic InitializedPointers InitializedThreads

/-- The original operand fields are evidence, not the pinned report's location
field. That field is just `object.address`. The payload is the specified
integer cell, not a reconstruction of the upstream `Loaded` AST. -/
inductive Detail where
  | signedIntLoad (object : ObjectFields) (result : Int)
  | signedIntStore (object : ObjectFields) (payload : Int)
  | fence
  deriving DecidableEq

def Detail.address : Detail → Option SameLoc.Address
  | .signedIntLoad o _ | .signedIntStore o _ => some o.address
  | .fence => none

structure Row where
  erase : GenericExtraction.ActionView
  detail : Detail
  deriving DecidableEq

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}

def specified (t : TargetInt) (cell : Option Int) : Option Int :=
  cell.filter fun n => decide (t.lo ≤ n ∧ n ≤ t.hi)

/-- Only the cell for the reported form is used. No value is synthesized for
an absent/out-of-range cell, and a fence carries no address or payload. -/
def detailAt (c : Projection p env t) (values : ScalarValues (ids p.metadata.preexec).length)
    (form : ConcreteRC11.Form) (i : Vertex p.metadata.preexec) : Option Detail :=
  Fin.cases none (fun j =>
    match form, c.cells j with
    | .load _, .memory o => (specified t (values.readResult (p.lift j))).map (.signedIntLoad o)
    | .store _, .memory o => (specified t (values.storePayload (p.lift j))).map (.signedIntStore o)
    | .fence _, .fence => some .fence
    | _, _ => none) i

/-- The generic visible rows, with their original finite indices. This uses
exactly the initialized candidate from the model/report boundary. -/
def visible (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (display : Bool) :
    List (Vertex p.metadata.preexec × GenericExtraction.ActionView) :=
  GenericExtraction.projectedIndexedActions p.metadata.preexec v
    ((p.decodedMetadata v (observations c flags) loc values).candidate w) display

def attach (c : Projection p env t) (values : ScalarValues (ids p.metadata.preexec).length)
    (entry : Vertex p.metadata.preexec × GenericExtraction.ActionView) : Option Row :=
  (detailAt c values entry.2.form entry.1).map (Row.mk entry.2)

/-- This enriches action rows only. It is not a second execution report and
does not check CAT, recompute relations, or expose hidden initial actions. -/
def rows (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (display : Bool) : Option (List Row) :=
  (visible c flags v loc w values display).mapM (attach c values)

/-- Read the choices and payload cells from the *same* bounded SMT model.
The caller can supply `InRange` from the existing model recovery theorem. -/
def decodeRows (c : Projection p env t) (flags : Flags p) (v : σ) (ρ : Silmaril.Logic.Smt.Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ) (display : Bool) : Option (List Row) := do
  let loc ← p.location (observations c flags)
  rows c flags v loc (WitnessSmt.decode ρ hr) (ScalarRfScript.decodeValues _ ρ) display

end Silmaril.Cerberus.Bmc.InitializedReport
