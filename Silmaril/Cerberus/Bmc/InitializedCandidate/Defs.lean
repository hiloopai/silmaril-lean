module

public import Silmaril.Cerberus.Bmc.DirectScalarCandidate.Defs
public import Silmaril.Cerberus.Bmc.ScalarParamInit.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedCandidate

open Core Preexec PreexecCat CoreVariadic

structure Profile (σ : Type) (param : ScalarParamInit.Parameter) (input : ScalarParamInit.ScalarInputs param)
    (keys : CoreDirectData.InputKeys) {M : MemoryModel} {a : Type} (e : E M a) where
  row : ScalarParamInit.Row
  projected : ScalarParamInit.project param input = some row
  body : DirectScalarCandidate.Profile σ keys e

def compile (σ : Type) (param : ScalarParamInit.Parameter) (input : ScalarParamInit.ScalarInputs param)
    {M : MemoryModel} {a : Type} (keys : CoreDirectData.InputKeys) (e : E M a) :
    Option (Profile σ param input keys e) := do
  match h : ScalarParamInit.project param input with
  | none => none
  | some row => return ⟨row, h, ← DirectScalarCandidate.compile σ keys e⟩

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}

def Profile.combined (p : Profile σ param input keys e) : ScalarParamInit.Generated σ := ⟨p.row, p.body.metadata⟩

/-- The synthetic first row is only for the finite entry API. Its empty path
is a placeholder, not a Core occurrence; use `init` to identify this row. -/
def Profile.metadata (p : Profile σ param input keys e) : CoreActionMetadata.Generated σ :=
  ⟨p.combined.preexec, ([], p.row.entry) :: p.body.metadata.rows, by
    simpa only [ScalarParamInit.Generated.entries, Profile.combined, List.map_cons, List.map_map,
      Function.comp_apply, Prod.snd] using
      ScalarParamInit.entries_aligned p.combined⟩

def Profile.init (p : Profile σ param input keys e) : Vertex p.metadata.preexec := ⟨0, Nat.zero_lt_succ _⟩

def Profile.lift (p : Profile σ param input keys e) (i : Vertex p.body.metadata.preexec) : Vertex p.metadata.preexec := i.succ

def Profile.liftPair (p : Profile σ param input keys e) (pair : Vertex p.body.metadata.preexec × Vertex p.body.metadata.preexec) :
    Vertex p.metadata.preexec × Vertex p.metadata.preexec := (p.lift pair.1, p.lift pair.2)

def Profile.table (p : Profile σ param input keys e) : CopyTable p.metadata p.body.generated.val.data where
  pairs := p.body.table.pairs.map p.liftPair
  exactIds := by rw [List.map_map]; exact p.body.table.exactIds
  kinds := by
    intro pair h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact p.body.table.kinds q hq

/-- The init span and reserved initial role come from the projected parameter.
Body spans, all signed intervals, ordinary thread tags and source flags are
supplied observations. `sameLoc` is derived separately by the span checker. -/
structure Inputs (p : Profile σ param input keys e) where
  span : Vertex p.body.metadata.preexec → SameLoc.Span
  sites : ScalarRfSmt.Sites (ids p.body.metadata.preexec).length
  initLo : Int
  initHi : Int
  thread : Vertex p.body.metadata.preexec → Nat
  wholeWriteUnspecified : Vertex p.body.metadata.preexec → Bool
  indexedWriteUnspecified : Vertex p.body.metadata.preexec → Vertex p.body.metadata.preexec → Bool

def Profile.sites (p : Profile σ param input keys e) (obs : Inputs p) :
    ScalarRfSmt.Sites (ids p.metadata.preexec).length :=
  Fin.cases (some ⟨.int, p.row.span.base.index, obs.initLo, obs.initHi⟩)
    (fun i => (obs.sites i).filter (fun site => site.base == (obs.span i).base.index))

def Profile.location (p : Profile σ param input keys e) (obs : Inputs p) :
    Option (Cat.Matrix (ids p.metadata.preexec).length) :=
  SameLoc.build (fun i => (p.combined.event obs.thread i).form.kind) (Fin.cases p.row.span obs.span)

def Profile.fixed (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) : WitnessSmt.Fixed (ids p.metadata.preexec).length :=
  (PreexecSmt.Metadata.mk (p.combined.event obs.thread) loc
    ⟨Fin.cases false obs.wholeWriteUnspecified,
      fun r => Fin.cases false (fun s => Fin.cases false (fun r' => obs.indexedWriteUnspecified r' s) r),
      fun _ => false, fun _ => none, fun _ _ => false⟩).fixed v

open Silmaril.Logic.Smt

def Profile.base (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) : Script :=
  ScalarRfScript.script p.table (p.sites obs) (p.fixed v obs loc)

/-- Reuse checked presence/integer equality. The left cell is the supplied
initializer integer, not an extra read or a solver choice. -/
def Profile.initPayloadTerm (p : Profile σ param input keys e) : Term :=
  let x := ScalarRfScript.inputs (n := (ids p.metadata.preexec).length) fun _ => true
  CoreCopySmt.copyTerm { x with
    readPresent := fun _ => .bool true
    readResult := fun _ => CoreCopySmt.integer p.row.input.specifiedInteger } p.init p.init

def Profile.scriptAt (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) : Script :=
  CatSmt.script (ScalarRfScript.declarations (ids p.metadata.preexec).length)
    ((p.base v obs loc).asserts ++ [p.initPayloadTerm])

def Profile.script (p : Profile σ param input keys e) (v : σ) (obs : Inputs p) : Option Script :=
  (p.location obs).map (p.scriptAt v obs)

/-- The finite semantic obligations, before the report visibility mask. -/
def Profile.Bounded (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) : Prop :=
  let x := p.fixed v obs loc
  WitnessSmt.Passes (ScalarRfSmt.decodedFixed (p.sites obs) x values) w ∧
    values.Copies x.active p.table.pairs ∧ values.storePayload p.init = some input.specifiedInteger

/-- Feed the decoded scalar checks into the existing generic extractor. The
extractor reports IDs/forms, not these scalar values or the supplied spans. -/
def Profile.decodedMetadata (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length) :
    PreexecSmt.Metadata p.metadata.preexec :=
  let x := p.fixed v obs loc
  ⟨x.event, x.sameLoc, (ScalarRfSmt.decodedFixed (p.sites obs) x values).value⟩

end Silmaril.Cerberus.Bmc.InitializedCandidate
