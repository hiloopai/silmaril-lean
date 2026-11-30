module

public import Silmaril.Formats.Dasl.CallGraph.Defs
public import Silmaril.Formats.Dasl.TranslationRecord.Relation

/-! # DASL translation records

The v1 record is a proposal against one independently chosen manifest. Its
provenance, code and target references participate in syntactic checking.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.TranslationRecord

open CallGraph (Provenance)

inductive Kind where
  | pure | buffer
  deriving DecidableEq, Repr

/-- Coordinates in the artifact named by the record header. Both the virtual
and the file spans are half-open and have the same byte count. -/
structure Extent where
  symbolTable : UInt64
  symbolIndex : UInt64
  va : UInt64
  fileOffset : UInt64
  size : UInt64
  deriving DecidableEq, Repr

structure Profile where
  sourceRepresentation : String
  targetRepresentation : String
  signature : String
  abi : String
  importState : String
  effect : String
  deriving DecidableEq, Repr

structure Decl where
  id : String
  kind : Kind
  extent : Extent
  profile : Profile
  sourceBytes : List UInt8
  targetRef : String
  deriving DecidableEq, Repr

inductive Status where
  | candidate
  | residual (ids : List String)
  deriving DecidableEq, Repr

structure Row where
  decl : Decl
  witnessIds : List String
  assumptionIds : List String
  status : Status
  deriving DecidableEq, Repr

structure Record where
  provenance : Provenance
  rows : List Row
  deriving DecidableEq, Repr

structure Manifest where
  provenance : Provenance
  required : List Decl
  deriving DecidableEq, Repr

/-- An adapter resolves a target in a fixed family and decides its own body
relation. The witness and assumption labels are outside the adapter input. -/
structure BodyChecker where
  Target : Kind → Type
  resolve : (kind : Kind) → String → Option (Target kind)
  Relates : (decl : Decl) → Target decl.kind → Prop
  decides : (decl : Decl) → (target : Target decl.kind) → Decidable (Relates decl target)

def BodyChecker.Matches (c : BodyChecker) (d : Decl) : Prop :=
  match c.resolve d.kind d.targetRef with
  | some target => c.Relates d target
  | none => False

instance (c : BodyChecker) (d : Decl) : Decidable (c.Matches d) := by
  unfold BodyChecker.Matches
  split
  · exact c.decides d _
  · exact isFalse id

def Decl.WF (d : Decl) : Prop :=
  d.id ≠ "" ∧ d.targetRef ≠ "" ∧
    0 < d.extent.size.toNat ∧ d.sourceBytes.length = d.extent.size.toNat ∧
    d.extent.va.toNat + d.extent.size.toNat ≤ 2 ^ 64 ∧
    d.extent.fileOffset.toNat + d.extent.size.toNat ≤ 2 ^ 64

instance (d : Decl) : Decidable d.WF :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def Row.Ready (c : BodyChecker) (r : Row) : Prop :=
  r.decl.WF ∧ r.status = .candidate ∧ c.Matches r.decl

instance (c : BodyChecker) (r : Row) : Decidable (r.Ready c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Exact required declarations, with unique function IDs on both sides. The
record order can differ from manifest order. -/
def Syntactic (c : BodyChecker) (m : Manifest) (r : Record) : Prop :=
  r.provenance = m.provenance ∧ r.provenance.validDigest ∧
    (m.required.map Decl.id).Nodup ∧ (r.rows.map (·.decl.id)).Nodup ∧
    (∀ row ∈ r.rows, row.decl ∈ m.required ∧ row.Ready c) ∧
    ∀ decl ∈ m.required, decl ∈ r.rows.map Row.decl

instance (c : BodyChecker) (m : Manifest) (r : Record) : Decidable (Syntactic c m r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem Syntactic.ready {c : BodyChecker} {m : Manifest} {r : Record} (h : Syntactic c m r)
    {row : Row} (member : row ∈ r.rows) : row.Ready c := (h.2.2.2.2.1 row member).2

theorem Syntactic.covers {c : BodyChecker} {m : Manifest} {r : Record} (h : Syntactic c m r)
    {decl : Decl} (member : decl ∈ m.required) : decl ∈ r.rows.map Row.decl := h.2.2.2.2.2 decl member

def check (c : BodyChecker) (m : Manifest) (r : Record) : Bool := decide (Syntactic c m r)

/-- Semantic interpretation selected by the consumer. Required declarations
refer to the scope of this particular record. -/
structure Semantics (c : BodyChecker) where
  Model : Prop
  Bound : Provenance → Decl → Prop
  Required : Decl → Prop
  Memory : Decl → Prop
  Observes : (decl : Decl) → c.Target decl.kind → Prop

def Semantics.Binding {c : BodyChecker} (s : Semantics c) (r : Record) : Prop :=
  ∀ row ∈ r.rows, s.Bound r.provenance row.decl

def Semantics.Coverage {c : BodyChecker} (s : Semantics c) (r : Record) : Prop :=
  ∀ decl, s.Required decl → decl ∈ r.rows.map Row.decl

def Semantics.MemoryReady {c : BodyChecker} (s : Semantics c) : Prop :=
  ∀ decl, s.Required decl → s.Memory decl

/-- Fix the whole declaration (including signature, profile and source
body) as the index before comparing offerings or semantic guarantees. -/
abbrev ResolvedRelation (c : BodyChecker) :=
  Relation (fun _ : Decl => Unit) (fun d : Decl => c.Target d.kind)

def Semantics.Offers {c : BodyChecker} (s : Semantics c) (r : Record) : ResolvedRelation c :=
  fun decl _ target => s.Required decl ∧ decl ∈ r.rows.map Row.decl ∧
    c.resolve decl.kind decl.targetRef = some target

def Semantics.Ceiling {c : BodyChecker} (s : Semantics c) (p : Provenance) : ResolvedRelation c :=
  fun decl _ target => s.Bound p decl ∧ s.Observes decl target

def Semantics.Valid {c : BodyChecker} (s : Semantics c) (r : Record) : Prop :=
  s.Model ∧ ∀ decl, s.Required decl →
    ∃ target, c.resolve decl.kind decl.targetRef = some target ∧ s.Ceiling r.provenance decl () target

def Semantics.Sound {c : BodyChecker} (s : Semantics c) : Prop :=
  ∀ p decl target, decl.WF → s.Model → s.Bound p decl → s.Memory decl →
    c.Relates decl target → s.Observes decl target

end Silmaril.Formats.Dasl.TranslationRecord
