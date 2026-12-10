module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Defs
public import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.Located.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized

open Core Core.Dynamics Preexec PreexecCat InitializedPointers
open PreexecSmt.FiniteValuations Silmaril.Logic.Smt

def intTy : Ctype := .mk [] (.basic (.integer (.signed .int)))

def parameter (binder : Sym) : ScalarParamInit.Parameter := ⟨binder, .object .pointer, intTy⟩

/-- A parameter-backed object and a separate ambient Boolean. Allocation
observations, target width and signed bounds are supplied. -/
structure Profile (a : Type) where
  binder : Sym
  ptr : Sym
  flag : Sym
  same : ptr.key = binder.key
  distinct : binder.key ≠ flag.key
  input : ScalarParamInit.ScalarInputs (parameter binder)
  target : TargetInt
  width : target.bytes = input.byteSize
  bounded : target.lo ≤ input.specifiedInteger ∧ input.specifiedInteger ≤ target.hi
  loc : Loc
  payload : a
  guardAnn : List Annot := []
  ptrAnn : List Annot := []

variable {a : Type} (p : Profile a)

def Profile.source : Source a where
  input := p.flag
  ptr := p.ptr
  ty := intTy
  order := .na
  pol := .pos
  loc := p.loc
  payload := p.payload
  otherwise := .mk [] (.loaded .integer) (.val (.loaded (.unspecified intTy)))
  guardAnn := p.guardAnn
  ptrAnn := p.ptrAnn

def deps : DependencyCandidates := ⟨[], [], []⟩

/-- Normal form of the checked generator, so the two vertices are available
without casts. See `generation` for equality on every source in this family. -/
def Profile.generated : ScalarParamInit.Generated (Fin 1 → Bool) :=
  let e : CoreActionMetadata.Entry := ⟨2, .pos, .load .na⟩
  let body : CorePreexec.Body (Fin 1 → Bool) :=
    .branch (fun v => v 0) (fun v => !(v 0)) (.action (e.leaf.action .pos)) .pure
  ⟨⟨parameter p.binder, p.input⟩, ⟨(body.sourceInput deps).build, [([0], e)], rfl⟩⟩

def Profile.env (b : Bool) : Env :=
  let f := initializerFields p.generated.row
  ((∅ : Env).insert p.binder (.object (.pointer (.allocated f.provenance f.address.index)))).insert
    p.flag (boolean b)

def Profile.cell : Cell := .memory (initializerFields p.generated.row)

def Profile.spans : Fin 2 → SameLoc.Span :=
  Fin.cases p.generated.row.span (fun _ => p.cell.addressSpan p.target p.generated.row.span)

def Profile.sites : ScalarRfSmt.Sites 2 :=
  Fin.cases (some ⟨.int, p.generated.row.span.base.index, p.target.lo, p.target.hi⟩)
    (fun _ => p.cell.site p.target)

/-- Candidate observation at the load. The store payload is fixed by the
projected parameter. Neither value is a variable of the tagged script. -/
def Profile.values (z : Int) : CoreVariadic.ScalarValues 2 :=
  ⟨Fin.cases none (fun _ => some z), Fin.cases (some p.generated.row.input.specifiedInteger) (fun _ => none)⟩

/-- Generated event roles and the location matrix certified by `located`,
before adding any candidate read observation. -/
def Profile.structural : PreexecSmt.Metadata p.generated.preexec :=
  ⟨p.generated.event (fun _ => 0), fun _ _ => true,
    ⟨fun _ => false, fun _ _ => false, fun _ => false, fun _ => none, fun _ _ => false⟩⟩

/-- The specified-only value checks are independent of the guard valuation. -/
def Profile.metadata (z : Int) : PreexecSmt.Metadata p.generated.preexec :=
  { p.structural with value :=
    (ScalarRfSmt.decodedFixed p.sites (p.structural.fixed fun _ => true) (p.values z)).value }

def Profile.atInput (z : Int) (b : Bool) (ρ : Model) : Prop :=
  (Selected.script (p.metadata z)).Holds ρ ∧ ρ (Selected.tagName 0) = .bool b

def choices : WitnessSmt.Choices 2 := ⟨fun _ => 0, fun i => i.val⟩

/-- Both lowerings visit the same source occurrence. Only the initialized
carrier reserves zero for the prefix. Address evaluation here is a static
operand fact even when the lexical trace skips the load. -/
structure SourceFacts (file : Program) (fuel : Nat) (b : Bool) (ρ : Model) : Prop where
  body : ∃ r, CheckedMetadata.generate [p.flag] 0 p.source.expr deps = some r ∧
    Readout p.source r file (p.env b) fuel b ρ
  projected : ScalarParamInit.project (parameter p.binder) p.input = some p.generated.row
  origin : List.Forall₂ (CoreActionMetadata.RowMatches CoreOccurrenceIds.idOf)
    (CoreActionMetadata.occurrences [] p.source.expr) p.generated.body.rows
  rows : p.generated.body.rows = [([0], ⟨2, .pos, .load .na⟩)]
  inventory : ids p.generated.preexec = [0, 2]
  unique : idsUnique p.generated.preexec
  initial : p.generated.event (fun _ => 0) (0 : Fin 2) = ⟨.initial, .store .na⟩
  ordinary : p.generated.event (fun _ => 0) (1 : Fin 2) = ⟨.ordinary 0, .load .na⟩
  decoded : Selected.decodeTags 1 ρ = fun _ => b
  active : (ids p.generated.preexec).filter (activeB p.generated.preexec (Selected.decodeTags 1 ρ)) =
    if b then [0, 2] else [0]
  address : operand p.source.load = some (.load p.ptr)
  resolved : resolve (InitializedPointerEnv.snapshot (p.env b)) (.load p.ptr) = some p.cell
  eval : evalUpdate ∅ fuel file (.mk p.ptrAnn () (.sym p.ptr)) (p.env b) =
    .ok (.object (.pointer (.allocated p.input.allocation p.input.base.index)))

/-- The selector is total. Guarding the raw RF relation removes the edge
on the inactive branch. A consistent checked report need not be race-free. -/
structure Outcome (z : Int) (b : Bool) (ρ : Model) (w : WitnessSmt.Choices 2) : Prop where
  represented : WitnessSmt.Represents ρ w
  passes : WitnessSmt.Passes ((p.metadata z).fixed fun _ => b) w
  clocks : w.clock 0 = 0 ∧ 0 < w.clock 1
  selected : b = true → w.rf 1 = 0 ∧ z = p.input.specifiedInteger
  edge : ∀ i j : Fin 2, let x := (p.metadata z).fixed (fun _ => b)
    ((x.witness w).rf.guard x.active) i j = true ↔ b = true ∧ i = 0 ∧ j = 1
  checked : ∀ display, ∃ r, ConcreteRC11.run p.generated.preexec (fun _ => b)
    ((p.metadata z).candidate w) display = .ok (.checked r) ∧ r.consistent = true

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized
