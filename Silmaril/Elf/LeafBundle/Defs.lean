module

public import Silmaril.Semantics.ModuleTranslation.Defs
public import Silmaril.X86.PureLeaf.CFG.Contract.Defs
public import Silmaril.X86.FramedLeaf.Contract.Defs
public import Silmaril.X86.FramedLeaf.Spill.Defs
public import Silmaril.X86.BufferLeaf.IR.Defs

/-! # Checked bundles of x86-64 ELF leaves

The file reader supplies the inventory of exact symbol slices. A separate
producer supplies outcomes and typed bodies. The checker joins them under a
named, ordered interface and validates each proposed translation.
-/

@[expose] public section

namespace Silmaril.Elf.LeafBundle

open Silmaril.Semantics.ModuleTranslation
open Silmaril.X86.Link.Abi (Conv)
open Silmaril.X86

/-- The register profile uses the machine's register and flag state as input.
Its result is observed in EAX. The buffer profiles use RDI and, for a store, ESI. -/
inductive Signature where
  | registers | readBE32 | writeBE32
  deriving DecidableEq, Repr

/-- Each contract ends at the first near return and includes its stack pop.
The constructors select the additional caller-visible data accesses. A framed
register body also stores and reloads the caller's RBP in the eight bytes below
the entry stack pointer, and a spilled body also stores and reloads its
arguments below that slot. Their runtime contracts record these accesses
exactly. -/
inductive Frame where
  | returnSlot | read4ThenReturn | write4ThenReturn
  deriving DecidableEq, Repr

def Signature.frame : Signature → Frame
  | .registers => .returnSlot
  | .readBE32 => .read4ThenReturn
  | .writeBE32 => .write4ThenReturn

inductive RegisterBody where
  /-- Register operations followed by the return. -/
  | straight (ops : List PureLeaf.RegisterOp)
  /-- An acyclic register CFG. -/
  | cfg (program : PureLeaf.CFG.Program)
  /-- Register operations inside the `push rbp; mov rbp, rsp` prologue and the
  `pop rbp; ret` epilogue. -/
  | framed (ops : List PureLeaf.RegisterOp)
  /-- A pinned `-O0` body that spills its arguments to the frame. Only rules
  with the register profile are accepted. -/
  | spilled (rule : FramedLeaf.Spill.Rule)

/-- The pinned spill rules whose result is observed in EAX. -/
def spillRegisters : FramedLeaf.Spill.Rule → Bool
  | .setlkTimeout => true
  | .get4 | .put4 => false

/-- A buffer body: the typed four-byte data path and the machine rule that
realizes it. -/
inductive BufferBody where
  /-- The whole-function `BufferLeaf` recipe. -/
  | recipe (ir : BufferLeaf.IR.Body)
  /-- The rule's pinned `-O0` body, which spills its arguments to the frame. -/
  | spilled (ir : BufferLeaf.IR.Body)
  deriving DecidableEq

/-- The pinned `-O0` spill rule of each buffer rule. -/
def bufferSpill : BufferLeaf.Rule → FramedLeaf.Spill.Rule
  | .get4 => .get4
  | .put4 => .put4

/-- The recipe form under the IR's constructor names, as the producer writes it. -/
def BufferBody.result (value : BufferLeaf.IR.Expr) : BufferBody := .recipe (.result value)

/-- The recipe form under the IR's constructor names, as the producer writes it. -/
def BufferBody.storeLE (value : BufferLeaf.IR.Expr) : BufferBody := .recipe (.storeLE value)

def Body : Signature → Type
  | .registers => RegisterBody
  | .readBE32 | .writeBE32 => BufferBody

/-- A bare IR body is the recipe form, also where a buffer signature's `Body`
is expected. -/
instance : Coe BufferLeaf.IR.Body BufferBody := ⟨.recipe⟩
instance : Coe BufferLeaf.IR.Body (Body .readBE32) := ⟨BufferBody.recipe⟩
instance : Coe BufferLeaf.IR.Body (Body .writeBE32) := ⟨BufferBody.recipe⟩

abbrev Decl := Declaration Signature Conv Frame
abbrev LeafInterface := Silmaril.Semantics.ModuleTranslation.Interface Unit Signature Conv Frame

structure RowDecl where
  declaration : Decl
  sourceSymbol : String
  deriving DecidableEq

/-- The definition name is the logical ID and is independent of artifact layout. -/
structure Manifest where
  name : String
  rows : List RowDecl
  imports : List Decl

def Manifest.interface (manifest : Manifest) : LeafInterface :=
  ⟨[], [], manifest.imports, manifest.rows.map (·.declaration)⟩

def Manifest.check (manifest : Manifest) : Bool :=
  !manifest.name.isEmpty && !manifest.rows.isEmpty && manifest.imports.isEmpty &&
    decide manifest.interface.WellFormed &&
    manifest.rows.all fun row =>
      !row.declaration.symbol.isEmpty && !row.sourceSymbol.isEmpty &&
        decide (row.declaration.abi = .sysv64 ∧
          row.declaration.contract = row.declaration.signature.frame)

inductive FileKind where
  | executable | shared | relocatable
  deriving DecidableEq, Repr

structure Artifact where
  id : String
  sha256 : String
  kind : FileKind
  deriving DecidableEq

/-- Address is the symbol's section-relative value for ET_REL and its ELF
virtual address for linked images. The file offset is absolute in both cases. -/
structure Extent where
  sha256 : String
  symbolTable : Nat
  symbolIndex : Nat
  sectionIndex : Nat
  fileOffset : Nat
  address : Nat
  size : Nat
  deriving DecidableEq, Repr

structure Slice where
  extent : Extent
  bytes : List Byte
  hasRelocation : Bool
  deriving DecidableEq

def Slice.functionObject (slice : Slice) : PureLeaf.FunctionObject :=
  ⟨⟨slice.extent.address, slice.bytes⟩, 0, .sysv64, []⟩

def Slice.bufferObject (slice : Slice) : BufferLeaf.Object :=
  { bytes := slice.bytes }

def Slice.check (artifact : Artifact) (slice : Slice) : Bool :=
  decide (slice.extent.sha256 = artifact.sha256 ∧
    0 < slice.extent.symbolTable ∧ 0 < slice.extent.symbolIndex ∧
    0 < slice.extent.sectionIndex ∧ 0 < slice.extent.size ∧
    slice.extent.size = slice.bytes.length ∧
    slice.extent.address + slice.extent.size < 2 ^ 64 ∧
    slice.extent.fileOffset + slice.extent.size < 2 ^ 64)

/-- The independent file inventory includes a row even when its symbol is absent. -/
structure RowReceipt where
  id : String
  sourceSymbol : String
  slice : Option Slice
  deriving DecidableEq

structure BuildReceipt where
  artifact : Artifact
  rows : List RowReceipt
  deriving DecidableEq

inductive Outcome (signature : Signature) where
  | missing
  | unsupported (extent : Extent) (reason : String)
  | translated (extent : Extent) (body : Body signature)

structure OfferedRow where
  row : RowDecl
  receipt : RowReceipt
  outcome : Outcome row.declaration.signature

structure Build where
  artifact : Artifact
  rows : List OfferedRow

structure Bundle where
  name : String
  builds : List Build

def checkRegisterBody (f : PureLeaf.FunctionObject) : RegisterBody → Bool
  | .straight ops => PureLeaf.checkRegisters f ops
  | .cfg program => PureLeaf.CFG.check f program
  | .framed ops => FramedLeaf.check f ops
  | .spilled rule => spillRegisters rule && FramedLeaf.Spill.check rule f.body

def checkBufferBody (slice : Slice) (rule : BufferLeaf.Rule) : BufferBody → Bool
  | .recipe ir =>
    BufferLeaf.checkObject rule slice.bufferObject && decide (ir = BufferLeaf.IR.recipe rule)
  | .spilled ir =>
    FramedLeaf.Spill.check (bufferSpill rule) slice.bytes && decide (ir = BufferLeaf.IR.recipe rule)

/-- Check the exact, relocation-free whole body against the proposed typed IR. -/
def checkBody (signature : Signature) (slice : Slice) (body : Body signature) : Bool :=
  decide (slice.extent.size = slice.bytes.length) && !slice.hasRelocation &&
  match signature, body with
    | .registers, body => checkRegisterBody slice.functionObject body
    | .readBE32, body => checkBufferBody slice .get4 body
    | .writeBE32, body => checkBufferBody slice .put4 body

def OfferedRow.check (artifact : Artifact) (offer : OfferedRow) : Bool :=
  decide (offer.receipt.id = offer.row.declaration.symbol ∧
    offer.receipt.sourceSymbol = offer.row.sourceSymbol) &&
  match offer.receipt.slice, offer.outcome with
  | none, .missing => true
  | some slice, .unsupported extent reason =>
    slice.check artifact && decide (slice.extent = extent) && !reason.isEmpty
  | some slice, .translated extent body =>
    slice.check artifact && decide (slice.extent = extent) &&
      checkBody offer.row.declaration.signature slice body
  | _, _ => false

def Build.receipt (build : Build) : BuildReceipt :=
  ⟨build.artifact, build.rows.map (·.receipt)⟩

def Build.interface (build : Build) (imports : List Decl) : LeafInterface :=
  ⟨[], [], imports, build.rows.map (·.row.declaration)⟩

def Build.check (manifest : Manifest) (build : Build) : Bool :=
  !build.artifact.id.isEmpty &&
    decide (build.artifact.sha256.length = 64 ∧ build.rows.map (·.row) = manifest.rows) &&
    build.rows.all (OfferedRow.check build.artifact)

/-- The inventories and offers must cover the same ordered builds and rows.
A producer may abstain on a present row with a recorded reason. -/
def Bundle.check (manifest : Manifest) (inventory : List BuildReceipt) (bundle : Bundle) : Bool :=
  manifest.check && decide (bundle.name = manifest.name) && !bundle.builds.isEmpty &&
    decide ((bundle.builds.map (·.artifact.id)).Nodup ∧
      (bundle.builds.map (·.artifact.sha256)).Nodup ∧
      bundle.builds.map Build.receipt = inventory) &&
    bundle.builds.all (Build.check manifest)

/-- Slots remain visible in all builds, including those without a translation. -/
def Source : BodyFamily Signature := ⟨fun _ => Option Slice⟩

def Target : BodyFamily Signature := ⟨fun s => Option (Body s)⟩

def OfferedRow.target (offer : OfferedRow) : Option (Body offer.row.declaration.signature) :=
  match offer.outcome with
  | .translated _ body => some body
  | _ => none

def Build.getRow (build : Build) {imports : List Decl} (f : (build.interface imports).Def) :
    OfferedRow :=
  build.rows[f.val]'(by simpa [interface] using f.isLt)

theorem Build.signature_getRow (build : Build) {imports : List Decl}
    (f : (build.interface imports).Def) :
    (build.interface imports).signature f = (build.getRow f).row.declaration.signature := by
  change ((build.rows.map (fun offer : OfferedRow => offer.row.declaration))[f.val]).signature = _
  simp [getRow]

def Build.source (build : Build) (imports : List Decl) : Module (build.interface imports) Source :=
  ⟨fun f => (build.getRow f).receipt.slice⟩

def Build.target (build : Build) (imports : List Decl) : Module (build.interface imports) Target :=
  ⟨fun f => cast (congrArg (fun s => Option (Body s)) (build.signature_getRow f).symm)
    (build.getRow f).target⟩

/-- Syntactic correspondence for a CFG includes exact partition and independent
decoding, a checked entry, and a strictly decreasing rank across each edge. -/
def CfgSyntax (f : PureLeaf.FunctionObject) (p : PureLeaf.CFG.Program) : Prop :=
  PureLeaf.CFG.covers f.body.length 0 p = true ∧
    (∃ entry, p.find 0 = some entry ∧ entry.flags = .unknown) ∧
    ∀ node ∈ p, node.checkDecode f = true ∧ node.allowed = true ∧
      ∀ next ∈ node.successors, node.checkEdge p next = true

def RegisterSyntax (f : PureLeaf.FunctionObject) : RegisterBody → Prop
  | .straight ops => ∃ code, Ext.decodeAll f.body.length f.body = some code ∧
      PureLeaf.RegisterRelates false code ops
  | .cfg program => CfgSyntax f program
  | .framed ops => ∃ code, Ext.decodeAll f.body.length f.body = some code ∧
      FramedLeaf.Relates code ops
  | .spilled rule => spillRegisters rule = true ∧ f.body = rule.bytes

def BufferSyntax (slice : Slice) (rule : BufferLeaf.Rule) : BufferBody → Prop
  | .recipe ir => slice.bytes = rule.bytes ∧ ir = BufferLeaf.IR.recipe rule
  | .spilled ir => slice.bytes = (bufferSpill rule).bytes ∧ ir = BufferLeaf.IR.recipe rule

/-- Syntactic correctness quantifies over no runtime state or placement. -/
def BodySyntax (signature : Signature) (slice : Slice) (body : Body signature) : Prop :=
  slice.extent.size = slice.bytes.length ∧ slice.hasRelocation = false ∧
  match signature, body with
    | .registers, body => RegisterSyntax slice.functionObject body
    | .readBE32, body => BufferSyntax slice .get4 body
    | .writeBE32, body => BufferSyntax slice .put4 body

def translation : Source ⟶ Target :=
  fun signature => {pair | match pair.2 with
    | none => True
    | some body => match pair.1 with
      | some slice => BodySyntax signature slice body
      | none => False}

def BufferRuntime (slice : Slice) (rule : BufferLeaf.Rule) : BufferBody → Prop
  | .recipe ir => BufferLeaf.ObjectCorrect rule slice.bufferObject ∧ BufferLeaf.IR.Implements ir rule
  | .spilled ir => slice.bytes = (bufferSpill rule).bytes ∧
      (∀ entry, FramedLeaf.Spill.Correct (bufferSpill rule) entry) ∧ BufferLeaf.IR.Implements ir rule

/-- The semantic contracts preserve their original entry and memory premises.
For buffers the candidate IR also implements the endian data effect. -/
def BodyRuntime (signature : Signature) (slice : Slice) (body : Body signature) : Prop :=
  match signature, body with
  | .registers, .straight ops => PureLeaf.RegisterCorrect slice.functionObject ops
  | .registers, .cfg program => PureLeaf.CFG.Correct slice.functionObject program
  | .registers, .framed ops => FramedLeaf.Correct slice.functionObject ops
  | .registers, .spilled rule =>
    slice.bytes = rule.bytes ∧ ∀ entry, FramedLeaf.Spill.Correct rule entry
  | .readBE32, body => BufferRuntime slice .get4 body
  | .writeBE32, body => BufferRuntime slice .put4 body

/-- Every build uses the shared interface and every translated slot is related
pointwise. The inventory equality fixes the exact attempted row coverage. -/
structure Bundle.Valid (manifest : Manifest) (inventory : List BuildReceipt) (bundle : Bundle) :
    Prop where
  name : bundle.name = manifest.name
  wellFormed : manifest.interface.WellFormed
  closed : manifest.imports = []
  frames : ∀ row ∈ manifest.rows, row.declaration.abi = .sysv64 ∧
    row.declaration.contract = row.declaration.signature.frame
  inventory_eq : bundle.builds.map Build.receipt = inventory
  buildIds : (bundle.builds.map (·.artifact.id)).Nodup
  artifactIds : (bundle.builds.map (·.artifact.sha256)).Nodup
  builds : ∀ build ∈ bundle.builds,
    build.rows.map (·.row) = manifest.rows ∧
    build.interface manifest.imports = manifest.interface ∧
    (build.source manifest.imports, build.target manifest.imports) ∈
      Module.rel translation (build.interface manifest.imports)

/-- The offered body agrees with the bytes and exact extent from the inventory. -/
def OfferedRow.Binds {offer : OfferedRow} (slice : Slice)
    (extent : Extent) (body : Body offer.row.declaration.signature) : Prop :=
  offer.receipt.slice = some slice ∧ offer.outcome = .translated extent body

end Silmaril.Elf.LeafBundle
