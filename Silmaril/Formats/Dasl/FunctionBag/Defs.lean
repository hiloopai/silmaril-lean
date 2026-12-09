module

public import Silmaril.Formats.Dasl.BasicIr.Defs
public import Silmaril.Formats.Dasl.CallGraph.Defs
public import Silmaril.Formats.Dasl.Resolve.Defs
public import Silmaril.Semantics.FunctionBag.Defs

/-! # Abstract-name DASL per-function objects and content-linked function bags

Defines two versioned DASL schemas parameterized by an arbitrary abstract CAS
name type `Name : Type`, independent of wire encoding, CID format, or hash
algorithm:

1. `silmaril/asm-function/v1` (`FunctionObj Name`): a complete per-function
   object separating stable logical identity (`LogicalId`), checked ABI/type
   interface (`AsmFuncType.FuncType`), optional raw symbol/ELF provenance
   (`SymbolProvenance`), exact implementation/body (`ImplBody Name`), untrusted
   claim/proof references (`ClaimRef Name`), and optional annotations.
2. `silmaril/function-bag/v1` (`BagManifest Name`): a function bag manifest
   separating stable logical member IDs, declared member ABI/types, abstract
   object links (`Link.obj target`) to per-function DASL objects, internal call
   wires by logical ID (so recursive call sets do not create cycles in object
   links), open imports, named exports, and explicit residual references with
   optional raw-blob links (`Link.blob`).

Inside Lean, `CasStore Name` supplies functional, consistent name↦object and
name↦raw-blob bindings with no SHA-256 or BLAKE3 recomputation and no
hash-injectivity assumption. Typed wire decoding (including BDASL with BLAKE3
CIDs) lives in the thin boundary adapter `Silmaril.Formats.Dasl.FunctionBag.Wire`,
and cryptographic name authentication is performed externally.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.FunctionBag

open Silmaril.Formats
open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType
open Silmaril.Formats.Dasl.BasicIr

/-! ### Logical function identity -/

/-- Manifest-scoped logical function identity `(owner, slot)` with exact 64-bit
wire representation, projecting injectively to `Semantics.FunctionBag.FunctionId`. -/
structure LogicalId where
  owner : UInt64
  slot : UInt64
  deriving DecidableEq, Repr

def LogicalId.toFunctionId (id : LogicalId) : Silmaril.Semantics.FunctionBag.FunctionId :=
  ⟨id.owner.toNat, id.slot.toNat⟩

def logicalIdLT (a b : LogicalId) : Prop :=
  a.owner < b.owner ∨ (a.owner = b.owner ∧ a.slot < b.slot)

instance : DecidableRel logicalIdLT :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∧ _))

/-! ### Per-function DASL object (`silmaril/asm-function/v1`) -/

def functionVersion : String := "silmaril/asm-function/v1"

/-- Raw symbol and binary extent provenance. Explicitly distinct from both
`LogicalId` (manifest identity) and the CAS `Name` (content-addressed reference). -/
structure SymbolProvenance where
  artifactSha256 : String
  rawSymbol : String
  sectionIndex : UInt64
  address : UInt64
  fileOffset : UInt64
  size : UInt64
  fileKind : String
  deriving DecidableEq, Repr

def validHexSha256 (s : String) : Prop :=
  s.length = 64 ∧ s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) = true

instance (s : String) : Decidable (validHexSha256 s) :=
  inferInstanceAs (Decidable (_ ∧ _))

def SymbolProvenance.WF (p : SymbolProvenance) : Prop :=
  validHexSha256 p.artifactSha256 ∧
  p.rawSymbol ≠ "" ∧
  0 < p.size.toNat ∧
  (p.fileKind = "executable" ∨ p.fileKind = "shared" ∨ p.fileKind = "relocatable") ∧
  p.address.toNat + p.size.toNat ≤ 2 ^ 64 ∧
  p.fileOffset.toNat + p.size.toNat ≤ 2 ^ 64

instance (p : SymbolProvenance) : Decidable p.WF :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

inductive Arch where
  | x86_64
  deriving DecidableEq, Repr

/-- Exact function implementation/body, keeping raw machine code, lifted IR,
paired machine+IR, and explicit opaque/untranslated bodies distinct. -/
inductive ImplBody (Name : Type) where
  | machineBytes (arch : Arch) (bytes : ByteArray) (hasRelocations : Bool)
  | ir (envelope : IrEnvelope Name)
  | paired (arch : Arch) (bytes : ByteArray) (hasRelocations : Bool) (envelope : IrEnvelope Name)
  | opaque (reason : String)

def ImplBody.envelope? {Name : Type} : ImplBody Name → Option (IrEnvelope Name)
  | .ir env | .paired _ _ _ env => some env
  | .machineBytes .. | .opaque _ => none

def ImplBody.bytes? {Name : Type} : ImplBody Name → Option ByteArray
  | .machineBytes _ bs _ | .paired _ bs _ _ => some bs
  | .ir _ | .opaque _ => none

def ImplBody.WF {Name : Type} (sig : TypeSig) : ImplBody Name → Prop
  | .machineBytes _ bs _ => 0 < bs.size
  | .ir env => env.WF ∧ env.sig = sig
  | .paired _ bs _ env => 0 < bs.size ∧ env.WF ∧ env.sig = sig
  | .opaque reason => reason ≠ ""

instance {Name : Type} (sig : TypeSig) (impl : ImplBody Name) : Decidable (impl.WF sig) := by
  cases impl <;> unfold ImplBody.WF <;> infer_instance

/-- Explicitly untrusted external claim or proof/translation-record reference.
Format decoding and bag resolution never verify the claim itself. -/
structure ClaimRef (Name : Type) where
  claimKind : String
  ref : String
  targetLink : Option (Link Name)
  note : String
  deriving DecidableEq

def ClaimRef.WF {Name : Type} (c : ClaimRef Name) : Prop :=
  c.claimKind ≠ "" ∧ c.ref ≠ ""

instance {Name : Type} (c : ClaimRef Name) : Decidable c.WF :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Complete per-function DASL object (`silmaril/asm-function/v1`) over an
abstract CAS `Name`. -/
structure FunctionObj (Name : Type) where
  id : LogicalId
  funcType : FuncType
  provenance : Option SymbolProvenance
  impl : ImplBody Name
  claims : List (ClaimRef Name)
  annotations : List Annotation

def FunctionObj.WF {Name : Type} (fn : FunctionObj Name) : Prop :=
  fn.funcType.WF ∧
  (match fn.provenance with
   | none => True
   | some p =>
     p.WF ∧
     match fn.impl.bytes? with
     | none => True
     | some bs => bs.size = p.size.toNat) ∧
  fn.impl.WF fn.funcType.typeSig ∧
  (∀ c ∈ fn.claims, c.WF) ∧
  AnnotationsWF fn.annotations

instance {Name : Type} (fn : FunctionObj Name) : Decidable fn.WF := by
  unfold FunctionObj.WF
  cases fn.provenance with
  | none => infer_instance
  | some _ => cases fn.impl.bytes? <;> infer_instance

def FunctionObj.check {Name : Type} (fn : FunctionObj Name) : Bool := decide fn.WF

abbrev CheckedFunctionObj (Name : Type) := { fn : FunctionObj Name // fn.WF }

def FunctionObj.checked? {Name : Type} (fn : FunctionObj Name) : Option (CheckedFunctionObj Name) :=
  if h : fn.WF then some ⟨fn, h⟩ else none

/-! ### Function bag manifest (`silmaril/function-bag/v1`) -/

def bagVersion : String := "silmaril/function-bag/v1"

inductive CallKind where
  | call | tail | indirect
  deriving DecidableEq, Repr

/-- One member in a function bag manifest: stable logical ID, declared ABI/type
interface, and abstract CAS object link (`Link.obj target`) to its `FunctionObj`. -/
structure MemberEntry (Name : Type) where
  id : LogicalId
  declaredType : FuncType
  target : Name
  deriving DecidableEq

/-- Internal call-graph edge identified purely by logical `LogicalId`s and site,
so mutually recursive functions do not induce cycles in CAS object links. -/
structure BagWire where
  caller : LogicalId
  site : UInt64
  target : LogicalId
  kind : CallKind
  deriving DecidableEq, Repr

def BagWire.key (w : BagWire) : LogicalId × UInt64 × LogicalId :=
  (w.caller, w.site, w.target)

def wireKeyLT (a b : LogicalId × UInt64 × LogicalId) : Prop :=
  logicalIdLT a.1 b.1 ∨
    (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ logicalIdLT a.2.2 b.2.2)))

instance : DecidableRel wireKeyLT :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∧ (_ ∨ _ ∧ _)))

structure BagImport where
  portName : String
  caller : LogicalId
  site : UInt64
  target : Option LogicalId
  symbol : String
  expectedType : FuncType
  kind : CallKind
  deriving DecidableEq, Repr

structure BagExport where
  portName : String
  target : LogicalId
  fromSite : Option (LogicalId × UInt64)
  symbol : String
  exportedType : FuncType
  deriving DecidableEq, Repr

structure ResidualRef (Name : Type) where
  owner : UInt64
  label : String
  blobLink : Option Name
  reason : String
  deriving DecidableEq

/-- Function bag manifest (`silmaril/function-bag/v1`) over an abstract CAS `Name`. -/
structure BagManifest (Name : Type) where
  bagName : String
  provenance : Option CallGraph.Provenance
  members : List (MemberEntry Name)
  wires : List BagWire
  imports : List BagImport
  exports : List BagExport
  residual : List (ResidualRef Name)
  annotations : List Annotation
  deriving DecidableEq

def BagManifest.memberIds {Name : Type} (m : BagManifest Name) : List LogicalId :=
  m.members.map MemberEntry.id

def BagManifest.findMember? {Name : Type} (m : BagManifest Name) (id : LogicalId) :
    Option (MemberEntry Name) :=
  m.members.find? (·.id == id)

def BagManifest.WF {Name : Type} (m : BagManifest Name) : Prop :=
  m.bagName ≠ "" ∧
  (match m.provenance with
   | none => True
   | some p => p.validDigest) ∧
  m.memberIds.IsChain logicalIdLT ∧
  (∀ entry ∈ m.members, entry.declaredType.WF) ∧
  (m.wires.map BagWire.key).IsChain wireKeyLT ∧
  (∀ w ∈ m.wires, w.caller ∈ m.memberIds ∧ w.target ∈ m.memberIds) ∧
  (m.imports.map BagImport.portName).IsChain (· < ·) ∧
  (∀ i ∈ m.imports, i.portName ≠ "" ∧ i.caller ∈ m.memberIds ∧ i.expectedType.WF) ∧
  (m.exports.map BagExport.portName).IsChain (· < ·) ∧
  (∀ e ∈ m.exports,
    e.portName ≠ "" ∧ e.target ∈ m.memberIds ∧ e.exportedType.WF ∧
    ∃ entry ∈ m.members, entry.id = e.target ∧ entry.declaredType = e.exportedType) ∧
  (∀ r ∈ m.residual, r.label ≠ "") ∧
  AnnotationsWF m.annotations

instance {Name : Type} (m : BagManifest Name) : Decidable m.WF := by
  unfold BagManifest.WF
  cases m.provenance <;> infer_instance

def BagManifest.check {Name : Type} (m : BagManifest Name) : Bool := decide m.WF

abbrev CheckedBagManifest (Name : Type) := { m : BagManifest Name // m.WF }

def BagManifest.checked? {Name : Type} (m : BagManifest Name) : Option (CheckedBagManifest Name) :=
  if h : m.WF then some ⟨m, h⟩ else none

/-! ### Projection to `Silmaril.Semantics.FunctionBag.Shape` -/

/-- Project a DASL `BagManifest Name` into the repository's semantic
`Semantics.FunctionBag.Shape`, preserving logical IDs, wires, typed imports,
and typed exports. -/
def BagManifest.toShape {Name : Type} (m : BagManifest Name) :
    Silmaril.Semantics.FunctionBag.Shape FuncType MemoryEffect where
  members := m.members.map fun entry => entry.id.toFunctionId
  wires := m.wires.map fun w => ⟨w.caller.toFunctionId, w.site.toNat, w.target.toFunctionId⟩
  imports := m.imports.map fun i =>
    ⟨⟨i.portName, (i.caller.toFunctionId, i.site.toNat), i.target.map LogicalId.toFunctionId⟩,
      i.symbol, i.expectedType, [i.expectedType.abi.memoryEffect]⟩
  exports := m.exports.map fun e =>
    ⟨⟨e.portName, e.target.toFunctionId,
        e.fromSite.map fun p => (p.1.toFunctionId, p.2.toNat)⟩,
      e.symbol, e.exportedType, [e.exportedType.abi.memoryEffect]⟩
  effects := [.none, .readOnly, .readWrite]

/-! ### Canonical DASL codecs polymorphic in `Name` -/

namespace Shape

variable {Name : Type}

def optCodec {α : Type} (c : Encode.TotalCodec α (Shallow Name)) :
    Encode.TotalCodec (Option α) (Shallow Name) where
  encode
    | none => .null
    | some a => Encode.list.encode [.string "some", c.encode a]
  decode?
    | .null => some none
    | tree => do
      match ← Encode.list.decode? tree with
      | [.string "some", payload] => (c.decode? payload).map some
      | _ => none
  recovers o := by cases o <;> simp [Encode.list, c.recovers]

def logicalId : Encode.TotalCodec LogicalId (Shallow Name) where
  encode id := Encode.list.encode [.i64 id.owner, .i64 id.slot]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.i64 o, .i64 s] => some ⟨o, s⟩
    | _ => none
  recovers _ := rfl

def symbolProvenance : Encode.TotalCodec SymbolProvenance (Shallow Name) where
  encode p := Encode.list.encode
    [.string p.artifactSha256, .string p.rawSymbol, .i64 p.sectionIndex,
      .i64 p.address, .i64 p.fileOffset, .i64 p.size, .string p.fileKind]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string sha, .string sym, .i64 sec, .i64 addr, .i64 off, .i64 sz, .string kind] =>
      some ⟨sha, sym, sec, addr, off, sz, kind⟩
    | _ => none
  recovers _ := rfl

def arch : Encode.TotalCodec Arch (Shallow Name) where
  encode
    | .x86_64 => .string "x86_64"
  decode?
    | .string "x86_64" => some .x86_64
    | _ => none
  recovers a := by cases a; rfl

def implBody : Encode.TotalCodec (ImplBody Name) (Shallow Name) where
  encode
    | .machineBytes a bs rel =>
      Encode.list.encode [.string "machine-bytes", arch.encode a, .bytes bs, .bool rel]
    | .ir env =>
      Encode.list.encode [.string "ir", BasicIr.Shape.envelope.encode env]
    | .paired a bs rel env =>
      Encode.list.encode
        [.string "paired", arch.encode a, .bytes bs, .bool rel, BasicIr.Shape.envelope.encode env]
    | .opaque reason =>
      Encode.list.encode [.string "opaque", .string reason]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string "machine-bytes", aTree, .bytes bs, .bool rel] =>
      return .machineBytes (← arch.decode? aTree) bs rel
    | [.string "ir", envTree] =>
      return .ir (← BasicIr.Shape.envelope.decode? envTree)
    | [.string "paired", aTree, .bytes bs, .bool rel, envTree] =>
      return .paired (← arch.decode? aTree) bs rel (← BasicIr.Shape.envelope.decode? envTree)
    | [.string "opaque", .string reason] =>
      some (.opaque reason)
    | _ => none
  recovers impl := by cases impl <;> simp [Encode.TotalCodec.recovers]

def claimRef : Encode.TotalCodec (ClaimRef Name) (Shallow Name) where
  encode c := Encode.list.encode
    [.string c.claimKind, .string c.ref, (optCodec Encode.link).encode c.targetLink, .string c.note]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string k, .string r, linkTree, .string note] =>
      return ⟨k, r, ← (optCodec Encode.link).decode? linkTree, note⟩
    | _ => none
  recovers c := by cases c; simp [Encode.TotalCodec.recovers]

def functionObj : Encode.TotalCodec (FunctionObj Name) (Shallow Name) where
  encode fn := Encode.list.encode
    [.string functionVersion,
      Encode.list.encode
        [logicalId.encode fn.id,
          AsmFuncType.Shape.body.encode fn.funcType,
          (optCodec symbolProvenance).encode fn.provenance,
          implBody.encode fn.impl,
          (Encode.listOf claimRef).encode fn.claims,
          (Encode.listOf AsmFuncType.Shape.annotation).encode fn.annotations]]
  decode? tree := do
    let [.string tag, body] ← Encode.list.decode? tree | none
    if tag ≠ functionVersion then none else
      match ← Encode.list.decode? body with
      | [idTree, tyTree, provTree, implTree, claimsTree, annsTree] =>
        return ⟨← logicalId.decode? idTree,
          ← AsmFuncType.Shape.body.decode? tyTree,
          ← (optCodec symbolProvenance).decode? provTree,
          ← implBody.decode? implTree,
          ← (Encode.listOf claimRef).decode? claimsTree,
          ← (Encode.listOf AsmFuncType.Shape.annotation).decode? annsTree⟩
      | _ => none
  recovers fn := by cases fn; simp [Encode.TotalCodec.recovers]

def callKind : Encode.TotalCodec CallKind (Shallow Name) where
  encode
    | .call => .string "call"
    | .tail => .string "tail"
    | .indirect => .string "indirect"
  decode?
    | .string "call" => some .call
    | .string "tail" => some .tail
    | .string "indirect" => some .indirect
    | _ => none
  recovers k := by cases k <;> rfl

def objLink : Encode.TotalCodec Name (Shallow Name) where
  encode name := .ref (.obj name)
  decode?
    | .ref (.obj name) => some name
    | _ => none
  recovers _ := rfl

def rawLink : Encode.TotalCodec Name (Shallow Name) where
  encode name := .ref (.blob name)
  decode?
    | .ref (.blob name) => some name
    | _ => none
  recovers _ := rfl

def memberEntry : Encode.TotalCodec (MemberEntry Name) (Shallow Name) where
  encode e := Encode.list.encode
    [logicalId.encode e.id, AsmFuncType.Shape.body.encode e.declaredType, objLink.encode e.target]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [idTree, tyTree, linkTree] =>
      return ⟨← logicalId.decode? idTree,
        ← AsmFuncType.Shape.body.decode? tyTree,
        ← objLink.decode? linkTree⟩
    | _ => none
  recovers e := by cases e; simp [Encode.TotalCodec.recovers]

def bagWire : Encode.TotalCodec BagWire (Shallow Name) where
  encode w := Encode.list.encode
    [logicalId.encode w.caller, .i64 w.site, logicalId.encode w.target, callKind.encode w.kind]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [cTree, .i64 site, tTree, kTree] =>
      return ⟨← logicalId.decode? cTree, site, ← logicalId.decode? tTree, ← callKind.decode? kTree⟩
    | _ => none
  recovers w := by cases w; simp [Encode.TotalCodec.recovers]

def bagImport : Encode.TotalCodec BagImport (Shallow Name) where
  encode i := Encode.list.encode
    [.string i.portName, logicalId.encode i.caller, .i64 i.site,
      (optCodec logicalId).encode i.target, .string i.symbol,
      AsmFuncType.Shape.body.encode i.expectedType, callKind.encode i.kind]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string name, cTree, .i64 site, tTree, .string sym, tyTree, kTree] =>
      return ⟨name, ← logicalId.decode? cTree, site, ← (optCodec logicalId).decode? tTree,
        sym, ← AsmFuncType.Shape.body.decode? tyTree, ← callKind.decode? kTree⟩
    | _ => none
  recovers i := by cases i; simp [Encode.TotalCodec.recovers]

def siteRef : Encode.TotalCodec (LogicalId × UInt64) (Shallow Name) where
  encode p := Encode.list.encode [logicalId.encode p.1, .i64 p.2]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [idTree, .i64 site] => return (← logicalId.decode? idTree, site)
    | _ => none
  recovers p := by cases p; simp [Encode.TotalCodec.recovers]

def bagExport : Encode.TotalCodec BagExport (Shallow Name) where
  encode e := Encode.list.encode
    [.string e.portName, logicalId.encode e.target,
      (optCodec siteRef).encode e.fromSite, .string e.symbol,
      AsmFuncType.Shape.body.encode e.exportedType]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string name, tTree, sTree, .string sym, tyTree] =>
      return ⟨name, ← logicalId.decode? tTree, ← (optCodec siteRef).decode? sTree,
        sym, ← AsmFuncType.Shape.body.decode? tyTree⟩
    | _ => none
  recovers e := by cases e; simp [Encode.TotalCodec.recovers]

def residualRef : Encode.TotalCodec (ResidualRef Name) (Shallow Name) where
  encode r := Encode.list.encode
    [.i64 r.owner, .string r.label, (optCodec rawLink).encode r.blobLink, .string r.reason]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.i64 owner, .string label, linkTree, .string reason] =>
      return ⟨owner, label, ← (optCodec rawLink).decode? linkTree, reason⟩
    | _ => none
  recovers r := by cases r; simp [Encode.TotalCodec.recovers]

def bagManifest : Encode.TotalCodec (BagManifest Name) (Shallow Name) where
  encode m := Encode.list.encode
    [.string bagVersion,
      Encode.list.encode
        [.string m.bagName,
          (optCodec CallGraph.Shape.provenance).encode m.provenance,
          (Encode.listOf memberEntry).encode m.members,
          (Encode.listOf bagWire).encode m.wires,
          (Encode.listOf bagImport).encode m.imports,
          (Encode.listOf bagExport).encode m.exports,
          (Encode.listOf residualRef).encode m.residual,
          (Encode.listOf AsmFuncType.Shape.annotation).encode m.annotations]]
  decode? tree := do
    let [.string tag, body] ← Encode.list.decode? tree | none
    if tag ≠ bagVersion then none else
      match ← Encode.list.decode? body with
      | [.string name, provTree, memTree, wireTree, impTree, expTree, resTree, annsTree] =>
        return ⟨name,
          ← (optCodec CallGraph.Shape.provenance).decode? provTree,
          ← (Encode.listOf memberEntry).decode? memTree,
          ← (Encode.listOf bagWire).decode? wireTree,
          ← (Encode.listOf bagImport).decode? impTree,
          ← (Encode.listOf bagExport).decode? expTree,
          ← (Encode.listOf residualRef).decode? resTree,
          ← (Encode.listOf AsmFuncType.Shape.annotation).decode? annsTree⟩
      | _ => none
  recovers m := by cases m; simp [Encode.TotalCodec.recovers]

end Shape

def FunctionObj.toDasl {Name : Type} (fn : FunctionObj Name) : Shallow Name :=
  Shape.functionObj.encode fn

def FunctionObj.fromDasl? {Name : Type} (tree : Shallow Name) : Option (FunctionObj Name) :=
  Shape.functionObj.decode? tree

def BagManifest.toDasl {Name : Type} (m : BagManifest Name) : Shallow Name :=
  Shape.bagManifest.encode m

def BagManifest.fromDasl? {Name : Type} (tree : Shallow Name) : Option (BagManifest Name) :=
  Shape.bagManifest.decode? tree

/-! ### Abstract CAS store and root-pinned bag resolution -/

/-- Functional abstract content-addressed store over arbitrary `Name`s.
Separates object blocks (`Shallow Name`, accessed via `Link.obj`) from raw byte
blobs (`ByteArray`, accessed via `Link.blob`). Name/digest authentication
(such as BDASL BLAKE3) is performed externally at the wire boundary, never
recomputed or assumed injective inside the core Lean kernel. -/
structure CasStore (Name : Type) where
  readObj : Name → Wire.ReadResult (Shallow Name)
  readBlob : Name → Wire.ReadResult ByteArray

/-- Project a `CasStore Name` to the repository's relational `Dasl.Store Name`. -/
def CasStore.toDaslStore {Name : Type} (store : CasStore Name) : Store Name where
  objects name tree := store.readObj name = .found tree
  blobs name bytes := store.readBlob name = .found bytes

/-- Construct an in-memory abstract `CasStore Name` from finite object and raw
blob association lists. -/
def CasStore.ofLists {Name : Type} [DecidableEq Name]
    (objs : List (Name × Shallow Name)) (blobs : List (Name × ByteArray) := []) :
    CasStore Name where
  readObj name :=
    match objs.find? (·.1 == name) with
    | none => .missing
    | some (_, tree) => .found tree
  readBlob name :=
    match blobs.find? (·.1 == name) with
    | none => .missing
    | some (_, bs) => .found bs

inductive ResolveError (Name : Type) where
  | missingRoot (root : Name)
  | invalidRootWire (root : Name)
  | foreignRootSchema (root : Name)
  | invalidManifest
  | danglingLink (id : LogicalId) (target : Name)
  | invalidMemberWire (id : LogicalId) (target : Name)
  | foreignOrBadSchema (id : LogicalId) (target : Name)
  | invalidFunctionObj (id : LogicalId) (target : Name)
  | idMismatch (expected actual : LogicalId) (target : Name)
  | interfaceMismatch (id : LogicalId) (target : Name)
  | irValidationFailed (id : LogicalId) (err : DialectError)
  | danglingBlobLink (label : String) (target : Name)
  | invalidBlobWire (label : String) (target : Name)
  deriving DecidableEq

/-- Resolve one manifest member entry against an abstract `CasStore Name`,
checking presence, wire/kind validity, `silmaril/asm-function/v1` schema,
`FunctionObj.WF`, logical ID equality, exact ABI/type interface agreement, and
optional IR dialect policy. -/
def resolveMember {Name : Type} (irPolicy : Option DecodePolicy)
    (store : CasStore Name) (entry : MemberEntry Name) :
    Except (ResolveError Name) (FunctionObj Name) :=
  match store.readObj entry.target with
  | .missing => .error (.danglingLink entry.id entry.target)
  | .invalidWire => .error (.invalidMemberWire entry.id entry.target)
  | .found tree =>
    match FunctionObj.fromDasl? tree with
    | none => .error (.foreignOrBadSchema entry.id entry.target)
    | some fn =>
      if !fn.check then
        .error (.invalidFunctionObj entry.id entry.target)
      else if fn.id ≠ entry.id then
        .error (.idMismatch entry.id fn.id entry.target)
      else if fn.funcType ≠ entry.declaredType then
        .error (.interfaceMismatch entry.id entry.target)
      else
        match irPolicy, fn.impl.envelope? with
        | some policy, some env =>
          match decodeIr policy env with
          | .ok _ => .ok fn
          | .error err => .error (.irValidationFailed entry.id err)
        | _, _ => .ok fn

def resolveMembers {Name : Type} (irPolicy : Option DecodePolicy)
    (store : CasStore Name) :
    List (MemberEntry Name) → Except (ResolveError Name) (List (MemberEntry Name × FunctionObj Name))
  | [] => .ok []
  | entry :: rest =>
    match resolveMember irPolicy store entry with
    | .error err => .error err
    | .ok fn =>
      match resolveMembers irPolicy store rest with
      | .error err => .error err
      | .ok tail => .ok ((entry, fn) :: tail)

theorem resolveMembers_map_fst {Name : Type} {irPolicy : Option DecodePolicy}
    {store : CasStore Name} :
    ∀ {members : List (MemberEntry Name)} {pairs : List (MemberEntry Name × FunctionObj Name)},
      resolveMembers irPolicy store members = .ok pairs →
      pairs.map Prod.fst = members
  | [], pairs, h => by simp [resolveMembers] at h; subst h; rfl
  | entry :: rest, pairs, h => by
    unfold resolveMembers at h
    cases h1 : resolveMember irPolicy store entry with
    | error _ => simp [h1] at h
    | ok fn =>
      simp only [h1] at h
      cases h2 : resolveMembers irPolicy store rest with
      | error _ => simp [h2] at h
      | ok tail =>
        simp only [h2] at h
        injection h with heq
        subst heq
        simp [resolveMembers_map_fst h2]

/-- Verify that every raw blob link referenced by a residual entry resolves in
`store.readBlob` (distinguishing missing blobs from invalid/object-codec links). -/
def resolveResiduals {Name : Type} (store : CasStore Name) :
    List (ResidualRef Name) → Except (ResolveError Name) Unit
  | [] => .ok ()
  | r :: rest =>
    match r.blobLink with
    | none => resolveResiduals store rest
    | some name =>
      match store.readBlob name with
      | .missing => .error (.danglingBlobLink r.label name)
      | .invalidWire => .error (.invalidBlobWire r.label name)
      | .found _ => resolveResiduals store rest

/-- A bag whose manifest is well-formed and every member link has resolved in
`CasStore Name` to a checked `FunctionObj Name` agreeing on logical identity
and ABI/type interface. -/
structure ResolvedBag {Name : Type} (manifest : BagManifest Name) where
  manifestWF : manifest.WF
  entries : List (MemberEntry Name × FunctionObj Name)
  covers : entries.map Prod.fst = manifest.members

def ResolvedBag.lookup {Name : Type} {manifest : BagManifest Name} (rb : ResolvedBag manifest)
    (id : LogicalId) : Option (FunctionObj Name) :=
  (rb.entries.find? (·.1.id == id)).map Prod.snd

theorem ResolvedBag.lookup_isSome_of_mem {Name : Type} {manifest : BagManifest Name}
    (rb : ResolvedBag manifest)
    {fid : Silmaril.Semantics.FunctionBag.FunctionId} (hmem : fid ∈ manifest.toShape.members) :
    ∃ p ∈ rb.entries, p.1.id.toFunctionId = fid := by
  simp only [BagManifest.toShape, List.mem_map] at hmem
  obtain ⟨entry, hentry, hfid⟩ := hmem
  have hentry' : entry ∈ rb.entries.map Prod.fst := rb.covers.symm ▸ hentry
  obtain ⟨p, hp, hpfst⟩ := List.mem_map.mp hentry'
  exact ⟨p, hp, hpfst.symm ▸ hfid⟩

/-- Materialize a `Silmaril.Semantics.FunctionBag.Bag` from a resolved DASL bag.
Each inventoried `FunctionId` maps directly to its resolved `FunctionObj Name`. -/
def ResolvedBag.toFunctionBag {Name : Type} {manifest : BagManifest Name}
    (rb : ResolvedBag manifest) :
    Silmaril.Semantics.FunctionBag.Bag manifest.toShape (FunctionObj Name) (ResidualRef Name) where
  body f :=
    match h : rb.entries.find? (fun p => p.1.id.toFunctionId == f.val) with
    | some p => p.2
    | none =>
      absurd h (by
        obtain ⟨p, hp, hfid⟩ := rb.lookup_isSome_of_mem f.property
        intro hnone
        have := List.find?_eq_none.mp hnone p hp
        simp [hfid] at this)
  residual := manifest.residual

/-- Resolve a complete DASL function bag manifest against an abstract `CasStore Name`. -/
def resolveBag {Name : Type} (irPolicy : Option DecodePolicy)
    (store : CasStore Name) (manifest : BagManifest Name) :
    Except (ResolveError Name) (ResolvedBag manifest) :=
  if hwf : manifest.WF then
    match hres : resolveMembers irPolicy store manifest.members with
    | .error err => .error err
    | .ok entries =>
      match resolveResiduals store manifest.residual with
      | .error err => .error err
      | .ok () => .ok ⟨hwf, entries, resolveMembers_map_fst hres⟩
  else
    .error .invalidManifest

/-- Root-pinned bag resolution: looks up the caller-supplied `root : Name` in
`store.readObj`, decodes the `silmaril/function-bag/v1` manifest, and resolves
all reachable member objects and residual raw blobs. -/
def resolveBagRoot {Name : Type} (irPolicy : Option DecodePolicy)
    (store : CasStore Name) (root : Name) :
    Except (ResolveError Name) ((m : BagManifest Name) × ResolvedBag m) :=
  match store.readObj root with
  | .missing => .error (.missingRoot root)
  | .invalidWire => .error (.invalidRootWire root)
  | .found tree =>
    match BagManifest.fromDasl? tree with
    | none => .error (.foreignRootSchema root)
    | some manifest =>
      match resolveBag irPolicy store manifest with
      | .error err => .error err
      | .ok rb => .ok ⟨manifest, rb⟩

end Silmaril.Formats.Dasl.FunctionBag
