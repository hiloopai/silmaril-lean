module

public import Silmaril.Dwarf.Line.Defs
public import Silmaril.Dwarf.Bindings.Projection.Defs

/-! # CU-local declaration, call and operation coordinates (DWARF 4/5 §§2.14, 3, 6.2) -/

@[expose] public section
namespace Silmaril.Dwarf.Line.Attribution

/-- One independent compiler read and file-number assignment. -/
def Read (ut : UnitTable) (h : History) (inv : Invocation) (n id : Nat) : Prop :=
  ∃ src, (∀ j, h.assigned n j ↔ j = id) ∧ (∀ other, h.opened id other ↔ other = src) ∧
    NamesInput ut.table inv.imageDir n src

/-- Used after checking the entire CU inventory once. An observation cannot
manufacture a file number outside the actual table. -/
def fileId (ut : UnitTable) (obs : Inputs) (n : Nat) : Bindings.Result Nat :=
  match ut.table.header.version.file? ut.table.matrix.files n, obs.assigned n with
  | some _, some id => .ok id
  | _, _ => .error .unavailable

abbrev Point := Bindings.SourcePoint Nat

/-- The concrete DIE must be in this CU. No inherited coordinates or
cross-CU catalog are consulted. The v5 zero policy requires both versions. -/
def point (ut : UnitTable) (obs : Inputs) (anchor : Bindings.Anchor)
    (policy := Bindings.FilePolicy.section214) (withColumn := true) : Bindings.Result Point := do
  if policy = .dwarf5Primary ∧ (ut.cu.header.version ≠ .v5 ∨ ut.table.header.version ≠ .v5) then
    throw .unsupported
  let die ← (Info.select "coordinate DIE" ut.cu.entries (·.pos == anchor.die.offset)).mapError
    Bindings.Projection.problem
  let c ← Bindings.Projection.coordinates ⟨ut.cu, die⟩ anchor
  c.resolve policy (fileId ut obs) withColumn

/-- Numeric attribute on the concrete DIE. Includes a nonnegative signed
constant such as a v5 implicit constant from the abbreviation. -/
def Number (d : Info.Die) (attr n : Nat) : Prop :=
  ∃ a, d.attribute attr = some a ∧ (a.value = .unsigned n ∨ a.value = .signed (Int.ofNat n))

def ColumnAttribute (u : Info.DebugUnit) (d : Info.Die) : Bindings.Anchor → Nat → Prop
  | .declaration _, code => code = 0x39
  | .call _, code => code = 0x57 ∧ (d.tag = 0x1d ∨ (u.header.version = .v5 ∧ d.tag = 0x48))

/-- Statement about the actual attributes and independent read. It makes
no reference to the executable projection or the observer's inventory. -/
def Describes (ut : UnitTable) (h : History) (inv : Invocation) (policy : Bindings.FilePolicy)
    (p : Point) : Prop :=
  (policy = .dwarf5Primary → ut.cu.header.version = .v5 ∧ ut.table.header.version = .v5) ∧
  p.anchor.die.object = ut.cu.header.id.objectId ∧
  ∃ d base n, Info.Selected ut.cu.entries (·.pos == p.anchor.die.offset) d ∧
    ColumnAttribute ut.cu d p.anchor base ∧ Number d (base+1) n ∧
    (n ≠ 0 ∨ policy = .dwarf5Primary) ∧ Read ut h inv n p.file ∧
    Number d (base+2) p.line ∧ p.line ≠ 0 ∧
    ∀ col, p.column = some col → col ≠ 0 ∧ Number d base col

/-- Positive-line attribution using the compiler's input ID. Zero column
means unspecified. The discriminator remains significant. -/
structure Mark where
  file : Nat
  line : Nat
  column : Nat
  discriminator : Nat
  deriving DecidableEq, Repr

def mark (row : Row) (id : Nat) : Option Mark :=
  if row.regs.line = 0 then none
  else some ⟨id, row.regs.line, row.regs.column, row.regs.discriminator⟩

/-- The original matrix and independent source histories define the relation.
A gap has no witness, while a line-zero row witnesses none. -/
def At (ut : UnitTable) (h : History) (inv : Invocation) (pc : PC) (x : Option Mark) : Prop :=
  ∃ s id, Consecutive ut.table.matrix.entries s ∧ s.covers pc ∧
    Read ut h inv s.row.regs.file id ∧ mark s.row id = x

/-- Return every covering row in emission order. An invalid operation
pointer or unresolved file fails the query. -/
def lookup (ut : UnitTable) (obs : Inputs) (pc : PC) : Bindings.Result (List (Option Mark)) := do
  let some hits := ut.table.lookup pc | throw .invalid
  hits.mapM fun s => do return mark s.row (← fileId ut obs s.row.regs.file)

/-- Finite domain chosen independently of the section. Column precision
is per DIE. PC attribution compares sets, including overlapping sequences. -/
structure Samples where
  points : List Point
  pcs : List PC
  sources : PC → List (Option Mark)
  policy : Bindings.FilePolicy := .section214

def agrees (ut : UnitTable) (obs : Inputs) (sample : Samples) : Bool :=
  sample.points.all (fun p => decide ((point ut obs p.anchor sample.policy p.column.isSome).toOption = some p)) &&
  sample.pcs.all fun pc =>
    match lookup ut obs pc with
    | .error _ => false
    | .ok xs => xs.all (· ∈ sample.sources pc) && (sample.sources pc).all (· ∈ xs)

/-- Load actual section bytes, check all files, then check every sample. -/
def check (image : Image) (start : Nat) (obs : Inputs) (sample : Samples) :
    Except LinkError UnitTable := do
  let ut ← checkUnit image start obs
  if agrees ut obs sample then .ok ut else .error (.mismatch "source coordinates")

/-- Compiler truth over an externally specified set of concrete coordinates
and an operation domain. Neither relation is derived from debug information. -/
structure Origin where
  files : History
  points : Point → Prop
  domain : PC → Prop
  sources : PC → Option Mark → Prop

structure Evidence (origin : Origin) (image : Image) (start : Nat) (obs : Inputs)
    (sample : Samples) : Prop where
  reads : Witnessed origin.files image (image.id start) obs
  points : ∀ p, p ∈ sample.points ↔ origin.points p
  covers : ∀ pc, origin.domain pc → pc ∈ sample.pcs
  sources : ∀ pc, origin.domain pc → ∀ x, x ∈ sample.sources pc ↔ origin.sources pc x

structure Correct (origin : Origin) (image : Image) (start : Nat) (ut : UnitTable)
    (inv : Invocation) (policy : Bindings.FilePolicy) : Prop where
  linked : Linked image start ut
  identified : Identified origin.files image start ut inv
  points : ∀ p, origin.points p → Describes ut origin.files inv policy p
  pcs : ∀ pc, origin.domain pc → ut.table.header.acceptsPC pc ∧
    ∀ x, At ut origin.files inv pc x ↔ origin.sources pc x

end Silmaril.Dwarf.Line.Attribution
