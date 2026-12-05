module

public import Silmaril.Elf.LeafBundle.Defs
public import Silmaril.Elf.TranslationRecord.Defs
public import Silmaril.Formats.Dasl.TranslationRecord.Codec

/-! # DASL v1 adapter for typed ELF leaf bundles

The consumer selects exact slices and target layouts independently. The
producer's catalog supplies typed bodies, which the leaf checker validates.
V1 carries the register layouts under its existing pure kind and the buffer
layouts under its buffer kind. The framed and spilled layouts name the frame
they write in their effect and assumption IDs.
-/

@[expose] public section

namespace Silmaril.Elf.LeafBundle.Dasl

open Silmaril.Formats.Dasl
open Silmaril.X86
open Silmaril.Elf.TranslationRecord (bufferProfile modelId)

abbrev WireDecl := TranslationRecord.Decl

inductive Layout where
  | straight | acyclic | framed | spilled | buffer | bufferSpilled
  deriving DecidableEq

def Layout.kind : Layout → TranslationRecord.Kind
  | .straight | .acyclic | .framed | .spilled => .pure
  | .buffer | .bufferSpilled => .buffer

def Layout.id : Layout → String
  | .straight => "register-straight/v1"
  | .acyclic => "register-acyclic/v1"
  | .framed => "register-framed/v1"
  | .spilled => "register-spilled/v1"
  | .buffer => "buffer-recipe/v1"
  | .bufferSpilled => "buffer-spilled/v1"

/-- The register effect: a framed body also writes the saved RBP below the
entry stack pointer, and a spilled body its whole frame. -/
def Layout.registerEffect : Layout → String
  | .framed => "eax-flags-saved-rbp-ret-slot/v1"
  | .spilled => "eax-flags-frame-ret-slot/v1"
  | _ => "eax-flags-ret-slot/v1"

def Signature.assumptionIds : Signature → List String
  | .registers => ["return-slot"]
  | .readBE32 => ["return-slot", "readable-buffer"]
  | .writeBE32 => ["return-slot", "writable-disjoint-buffer"]

/-- A framed body additionally needs the writable frame slot, and a spilled
body its writable frame. -/
def Layout.assumptionIds (layout : Layout) (sig : Signature) : List String :=
  match layout with
  | .framed => Signature.assumptionIds sig ++ ["writable-frame-slot"]
  | .spilled | .bufferSpilled => Signature.assumptionIds sig ++ ["writable-frame"]
  | _ => Signature.assumptionIds sig

/-- The buffer profile: a spilled body also writes its frame below the entry
stack pointer. -/
def bufferLayoutProfile (layout : Layout) (rule : BufferLeaf.Rule) : TranslationRecord.Profile :=
  match layout, rule with
  | .bufferSpilled, .get4 =>
    { bufferProfile .get4 with targetRepresentation := layout.id, effect := "read4-frame-ret-slot/v1" }
  | .bufferSpilled, .put4 =>
    { bufferProfile .put4 with targetRepresentation := layout.id, effect := "write4-frame-ret-slot/v1" }
  | _, rule => bufferProfile rule

def targetRef (row : RowDecl) : String := row.declaration.symbol ++ "/body/v1"

/-- A manifest entry fixed by the consumer, including the binding fields that
v1 does not encode, such as the defining section index and relocation flag. -/
structure Entry where
  row : RowDecl
  slice : Slice
  layout : Layout

def Entry.decl (fileKind : FileKind) (entry : Entry) : WireDecl :=
  let span := entry.slice.extent
  let profile : TranslationRecord.Profile := match entry.row.declaration.signature with
    | .registers =>
      ⟨"x86-64", entry.layout.id, "registers", "sysv64", "no-imports/v1",
        entry.layout.registerEffect⟩
    | .readBE32 => bufferLayoutProfile entry.layout .get4
    | .writeBE32 => bufferLayoutProfile entry.layout .put4
  let profile := match fileKind with
    | .relocatable => { profile with sourceRepresentation := "x86-64/elf-section-relative/v1" }
    | _ => profile
  ⟨entry.row.declaration.symbol, entry.layout.kind,
   ⟨span.symbolTable.toUInt64, span.symbolIndex.toUInt64, span.address.toUInt64,
     span.fileOffset.toUInt64, span.size.toUInt64⟩, profile,
   entry.slice.bytes.map (·.toNat.toUInt8), targetRef entry.row⟩

def provenance (name : String) (artifact : Artifact) : CallGraph.Provenance :=
  ⟨artifact.sha256, modelId, name ++ "/" ++ artifact.id ++ "/v1"⟩

def manifest (name : String) (artifact : Artifact) (entries : List Entry) :
    TranslationRecord.Manifest :=
  ⟨provenance name artifact, entries.map (Entry.decl artifact.kind)⟩

def RegisterBody.layout : RegisterBody → Layout
  | .straight _ => .straight
  | .cfg _ => .acyclic
  | .framed _ => .framed
  | .spilled _ => .spilled

def BufferBody.layout : BufferBody → Layout
  | .recipe _ => .buffer
  | .spilled _ => .bufferSpilled

def bodyLayout : (sig : Signature) → Body sig → Layout
  | .registers, body => RegisterBody.layout body
  | .readBE32, body | .writeBE32, body => BufferBody.layout body

/-- Project a producer offer to the v1 proposal. Residual outcomes retain
their typed bundle receipts and reasons in the companion inventory report. -/
def offerRow (fileKind : FileKind) (offer : OfferedRow) : Option TranslationRecord.Row :=
  match offer.receipt.slice, offer.outcome with
  | some slice, .translated span body =>
    let sig := offer.row.declaration.signature
    let layout := bodyLayout sig body
    let entry : Entry := ⟨offer.row, { slice with extent := span }, layout⟩
    some ⟨entry.decl fileKind, [layout.id], layout.assumptionIds sig, .candidate⟩
  | _, _ => none

def record (name : String) (build : Build) : TranslationRecord.Record :=
  ⟨provenance name build.artifact, build.rows.filterMap (offerRow build.artifact.kind)⟩

def Target : TranslationRecord.Kind → Type
  | .pure => RegisterBody
  | .buffer => BufferBody

def resolveBody : (kind : TranslationRecord.Kind) → (sig : Signature) →
    Outcome sig → Option (Target kind)
  | .pure, .registers, .translated _ body => some body
  | .buffer, .readBE32, .translated _ body | .buffer, .writeBE32, .translated _ body => some body
  | _, _, _ => none

def resolve (offers : List OfferedRow) (kind : TranslationRecord.Kind) (ref : String) :
    Option (Target kind) := do
  let offer ← offers.find? fun o => targetRef o.row == ref
  resolveBody kind offer.row.declaration.signature offer.outcome

def Entry.check (entry : Entry) : (kind : TranslationRecord.Kind) → Target kind → Bool
  | .pure, target =>
    decide (entry.row.declaration.signature = .registers ∧ entry.layout = RegisterBody.layout target) &&
      checkBody .registers entry.slice target
  | .buffer, target =>
    decide (entry.layout = BufferBody.layout target) &&
      match entry.row.declaration.signature with
      | .registers => false
      | .readBE32 => checkBody .readBE32 entry.slice target
      | .writeBE32 => checkBody .writeBE32 entry.slice target

def Entry.runtime (entry : Entry) : (kind : TranslationRecord.Kind) → Target kind → Prop
  | .pure, target => BodyRuntime .registers entry.slice target
  | .buffer, target =>
    match entry.row.declaration.signature with
    | .registers => False
    | .readBE32 => BodyRuntime .readBE32 entry.slice target
    | .writeBE32 => BodyRuntime .writeBE32 entry.slice target

def findEntry (artifact : Artifact) (entries : List Entry) (decl : WireDecl) : Option Entry :=
  entries.find? fun e => e.slice.check artifact && decide (e.decl artifact.kind = decl)

def Relates (artifact : Artifact) (entries : List Entry) (decl : WireDecl)
    (target : Target decl.kind) : Prop :=
  match findEntry artifact entries decl with
  | some entry => entry.check decl.kind target = true
  | none => False

def decides (artifact : Artifact) (entries : List Entry) (decl : WireDecl)
    (target : Target decl.kind) : Decidable (Relates artifact entries decl target) := by
  unfold Relates
  split
  · exact inferInstanceAs (Decidable (_ = true))
  · exact isFalse id

def checker (artifact : Artifact) (entries : List Entry) (offers : List OfferedRow) :
    TranslationRecord.BodyChecker :=
  ⟨Target, resolve offers, Relates artifact entries, decides artifact entries⟩

def Observes (artifact : Artifact) (entries : List Entry) (decl : WireDecl)
    (target : Target decl.kind) : Prop :=
  match findEntry artifact entries decl with
  | some entry => entry.runtime decl.kind target
  | none => False

/-- Binding is relative to the admitted catalog. The first-return obligations
for placement, stack and memory live inside `BodyRuntime`. -/
def semantics (name : String) (artifact : Artifact) (entries : List Entry)
    (offers : List OfferedRow) : TranslationRecord.Semantics (checker artifact entries offers) where
  Model := (provenance name artifact).modelId = modelId
  Bound p d := p = provenance name artifact ∧ d ∈ (manifest name artifact entries).required
  Required d := d ∈ (manifest name artifact entries).required
  Memory _ := True
  Observes := Observes artifact entries

end Silmaril.Elf.LeafBundle.Dasl
