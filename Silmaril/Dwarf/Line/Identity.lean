module

public import Silmaril.Dwarf.Line.Unit

/-! # Source identity against an independent compiler execution -/

@[expose] public section
namespace Silmaril.Dwarf.Line

/-- The primary input is a compiler source ID, independent of DWARF numbering. -/
structure Invocation where
  imageDir : Path
  cwd : Path
  primary : Nat
  deriving DecidableEq, Repr

/-- Executable observations of one CU. Several numbers can refer to one input. -/
structure Inputs where
  invocation : Invocation
  assigned : Nat → Option Nat
  opened : Nat → Option Input

/-- Independent semantics of a single compiler execution. The client supplies
the event predicates from its compiler, including which object and CU it emitted. -/
structure History where
  emitted : Image → Info.UnitId → Invocation → Prop
  assigned : Nat → Nat → Prop
  opened : Nat → Input → Prop

/-- A proof obligation, never inferred from a DWARF string, digest or inventory.
Each successful observation must have a unique witness in this execution. -/
structure Witnessed (history : History) (image : Image) (cu : Info.UnitId) (obs : Inputs) : Prop where
  emitted : history.emitted image cu obs.invocation
  assigned : ∀ n id, obs.assigned n = some id → ∀ other, history.assigned n other ↔ other = id
  opened : ∀ id src, obs.opened id = some src → ∀ other, history.opened id other ↔ other = src

def Version.number (v : Version) (ordinal : Nat) : Nat :=
  match v with
  | .v4 => ordinal + 1
  | .v5 => ordinal

/-- A binding for an actual numbered file, including its resolved spelling and
every standard content check for which the producer supplies information. -/
def NamesInput (t : Table) (imageDir : Path) (n : Nat) (src : Input) : Prop :=
  ∃ f key, t.header.version.file? t.matrix.files n = some f ∧
    t.header.resolve t.matrix.files n = some key ∧
    key.Names imageDir src.path ∧ f.Describes src

/-- The first entry spells the primary name. V4 uses the stricter ordinary
producer profile with the primary at file 1. V5 requires file 0. -/
def Primary (ut : UnitTable) (inv : Invocation) (src : Input) : Prop :=
  Anchored inv.imageDir ut.compDir inv.cwd ∧
  (FileKey.mk ut.compDir [] ut.name).Names inv.imageDir src.path ∧
  ∃ f, ut.table.header.files[0]? = some f ∧ f.name = ut.name

/-- The final table must still assign every row the same file as at emission. -/
def Table.keeps (t : Table) (r : Row) : Prop :=
  (t.header.version.file? t.matrix.files r.regs.file).isSome ∧
  t.header.resolve t.matrix.files r.regs.file = some r.key

instance (t : Table) (r : Row) : Decidable (t.keeps r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Source identity without any reference to an observer's input inventory.
Each DWARF number has one compiler ID and one actual read, even if two
different inputs have the same path, timestamp, length or checksum. -/
structure Identified (history : History) (image : Image) (start : Nat)
    (ut : UnitTable) (inv : Invocation) : Prop where
  emitted : history.emitted image (image.id start) inv
  primary : ∃ src, history.opened inv.primary src ∧
    history.assigned (ut.table.header.version.number 0) inv.primary ∧ Primary ut inv src
  files : ∀ n f, ut.table.header.version.file? ut.table.matrix.files n = some f →
    ∃ id src, (∀ id', history.assigned n id' ↔ id' = id) ∧
      (∀ src', history.opened id src' ↔ src' = src) ∧ NamesInput ut.table inv.imageDir n src
  rows : ∀ r, .row r ∈ ut.table.matrix.entries → ut.table.keeps r

def checkFile (t : Table) (obs : Inputs) (n : Nat) : Bool :=
  match t.header.version.file? t.matrix.files n, t.header.resolve t.matrix.files n,
      obs.assigned n with
  | some f, some key, some id =>
    match obs.opened id with
    | none => false
    | some src =>
      decide (key.resolvePosix obs.invocation.imageDir = some src.path ∧ f.Describes src)
  | _, _, _ => false

def checkPrimary (ut : UnitTable) (obs : Inputs) : Bool :=
  let inv := obs.invocation
  match ut.table.header.files[0]?, obs.opened inv.primary with
  | some f, some src =>
    decide (obs.assigned (ut.table.header.version.number 0) = some inv.primary ∧
      anchor inv.imageDir ut.compDir = inv.cwd ∧ f.name = ut.name ∧
      (FileKey.mk ut.compDir [] ut.name).resolvePosix inv.imageDir = some src.path)
  | _, _ => false

/-- Enumerate the decoded files, including v4 dynamic additions. A missing
observation cannot shrink the checked domain. -/
def checkInputs (ut : UnitTable) (obs : Inputs) : Bool :=
  let t := ut.table
  checkPrimary ut obs &&
    (List.range t.matrix.files.size).all (fun i => checkFile t obs (t.header.version.number i)) &&
    t.matrix.entries.all (fun e => match e with | .stop _ => true | .row r => decide (t.keeps r))

/-- Byte-to-file validation. Use with a proof of `Witnessed` to conclude
`Identified`. Point and interval source correctness remain separate obligations. -/
def checkUnit (image : Image) (start : Nat) (obs : Inputs) : Except LinkError UnitTable := do
  let ut ← openUnit image start
  if checkInputs ut obs then .ok ut else .error (.mismatch "compiler inputs")

end Silmaril.Dwarf.Line
