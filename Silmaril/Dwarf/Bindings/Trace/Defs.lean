module

public import Silmaril.Dwarf.Bindings.Inline.Defs
public import Silmaril.Dwarf.Bindings.Globals.Defs
public import Silmaril.Dwarf.Line.Defs

/-! # Inline call ancestry, source lines and local storage across sampled PCs -/

@[expose] public section
namespace Silmaril.Dwarf.Bindings.Trace

/-- Independent line contribution identity and relocated bytes for the physical CU. -/
structure Input where
  cat : Info.Catalog
  profile : Info.Profile
  pin : Info.Target
  scopes : Inline.Evidence
  sections : SectionInputs
  unit : Info.UnitId
  stmtList : Nat
  line : Line.Context
  policy : FilePolicy := .section214

def lineError : Line.Error → Problem
  | .unsupported .. | .wire .unsupportedWidth => .unsupported
  | .wire .missingSection => .unavailable
  | _ => .invalid

abbrev Bound (i : Input) : Prop :=
  i.pin.owner.header.id = i.unit ∧
    i.pin.owner.root.attribute 0x10 = some ⟨0x10, 0x17, .unsigned i.stmtList⟩

abbrev Compatible (i : Input) (t : Line.Table) : Prop :=
  t.header.maxOps = 1 ∧ t.header.addressSize = i.pin.owner.header.addressSize ∧
    ((t.header.version = .v4 ∧ i.pin.owner.header.version = .v4) ∨
     (t.header.version = .v5 ∧ i.pin.owner.header.version = .v5))

def table (i : Input) : Result Line.Table := do
  if (i.pin.owner.root.attribute 0x10).isNone then throw .unavailable
  unless Bound i do throw .conflict
  if (i.line.sections .line).isNone then throw .unavailable
  let t ← (Line.decodeAt i.line i.stmtList).mapError lineError
  unless Compatible i t do throw .unsupported
  return t

/-- Only concrete DIEs from the selected CU may index this file table. -/
def files (i : Input) (t : Line.Table) (u : Info.UnitId) (n : Nat) : Result Line.FileKey :=
  if u ≠ i.unit then .error .conflict
  else match t.header.resolve t.matrix.files n with
  | some f => .ok f
  | none => .error .unavailable

/-- Innermost inline first. The physical root has no inline call anchor. -/
def calls : Scope → List DieId
  | .subprogram .. => []
  | .lexical parent .. => calls parent
  | .inlined caller fn _ => fn.die :: calls caller

abbrev Point := SourcePoint Line.FileKey

def checkCalls (i : Input) (t : Line.Table) : List DieId → List Point → Result Unit
  | [], [] => .ok ()
  | id :: rest, point :: ps => do
    validatePoint i.cat i.profile (.call id) i.policy (files i t) point.column.isSome (.ok point)
    checkCalls i t rest ps
  | _, _ => .error .incomplete

def CallTrue (i : Input) (t : Line.Table) (id : DieId) (point : Point) : Prop :=
  ∃ a c, Info.AtDestination i.cat (.info id.object id.offset) a ∧ a.owner.header.id = i.unit ∧
    Projection.coordinates a (.call id) = .ok c ∧ point.anchor = .call id ∧
    c.Denotes i.policy (files i t i.unit) point.column.isSome point

/-- A synchronized observation. Source line precision excludes column and discriminator.
Call points may request column precision independently. -/
structure Sample where
  pc : Nat
  machine : Location.Machine
  frameBase : Option Nat
  file : Line.FileKey
  line : Nat
  callers : List Point
  value : Result (Observation Location.Expected)
  mode : Constant.Mode := .raw

/-- Single covering row only. Never choose the first of several sequences. -/
def checkLine (t : Line.Table) (x : Sample) : Result Unit :=
  match t.lookup ⟨x.pc, 0⟩ with
  | none => .error .invalid
  | some [] => .error .unavailable
  | some [a] =>
    if a.row.regs.line = 0 then .error .incomplete
    else if a.row.key = x.file ∧ a.row.regs.line = x.line then .ok ()
    else .error .mismatch
  | some _ => .error .ambiguous

def LineTrue (t : Line.Table) (x : Sample) : Prop :=
  ∃ a, t.lookup ⟨x.pc, 0⟩ = some [a] ∧ Line.Consecutive t.matrix.entries a ∧
    a.covers ⟨x.pc, 0⟩ ∧ a.row.key = x.file ∧ a.row.regs.line = x.line ∧ x.line ≠ 0

def storage (i : Input) (x : Sample) (bits : Nat) : DieId → Result Location.Locations :=
  concreteStorage i.cat (Globals.storage i.sections x.mode bits)

/-- Reselect at each PC, including when key is an abstract source shared by instances. -/
def check (i : Input) (rows : List Binding) (t : Line.Table) (key : Key)
    (x : Sample) : Except CheckError Unit := do
  if x.pc ≠ x.machine.pc then throw (.binding .mismatch)
  if i.pin.owner.header.addressSize ≠ x.machine.size.bytes then throw (.binding .conflict)
  let b ← (lookup (.ok rows) x.pc key).mapError CheckError.binding
  (checkLine t x).mapError CheckError.binding
  (checkCalls i t (calls b.owner) x.callers).mapError CheckError.binding
  let obs ← x.value.mapError CheckError.binding
  if obs.value.layout.isNone then throw (.binding .incomplete)
  validateLocal (.ok rows) key (storage i x obs.value.bits) x.machine x.frameBase x.value

def At (i : Input) (rows : List Binding) (t : Line.Table) (key : Key) (x : Sample) : Prop :=
  x.pc = x.machine.pc ∧ i.pin.owner.header.addressSize = x.machine.size.bytes ∧ LineTrue t x ∧
    ∃ b obs ls, Unique rows (Binding.Matches x.pc key) b ∧ Inline.Live i.scopes b.owner x.pc ∧
      (calls b.owner).length = x.callers.length ∧
      (∀ pair ∈ (calls b.owner).zip x.callers, CallTrue i t pair.1 pair.2) ∧
      x.value = .ok (b.observe obs) ∧ obs.layout.isSome ∧
      storage i x obs.bits b.entity.die = .ok ls ∧
      Location.AtPCTrue b.locationScope ls x.machine x.frameBase obs

/-- Preserve the index, independent PC and specific fault of the first failing sample. -/
inductive Error where
  | setup (problem : Problem)
  | sample (index pc : Nat) (reason : CheckError)
  deriving DecidableEq, Repr

def walk (i : Input) (bs : List Binding) (t : Line.Table) (key : Key) :
    Nat → List Sample → Except Error Unit
  | _, [] => .ok ()
  | n, x :: xs => do
    (check i bs t key x).mapError (Error.sample n x.pc)
    walk i bs t key (n + 1) xs

def validate (i : Input) (key : Key) (xs : List Sample) : Except Error Unit := do
  if xs.isEmpty then throw (.setup .incomplete)
  let rows ← (Inline.collect i.cat i.profile i.sections.tables i.pin i.scopes).mapError Error.setup
  let t ← (table i).mapError Error.setup
  walk i rows t key 0 xs

def Correct (i : Input) (key : Key) (xs : List Sample) : Prop :=
  xs ≠ [] ∧ Bound i ∧ ∃ rows t start rest,
    Inline.Complete i.cat i.profile i.sections.tables i.pin i.scopes rows ∧ Compatible i t ∧
    i.line.sections .line = some start.data ∧ start.pos = i.stmtList ∧
    start.limit = start.data.size ∧ Line.Encodes i.line start t rest ∧
    ∀ x ∈ xs, At i rows t key x

end Silmaril.Dwarf.Bindings.Trace
end
