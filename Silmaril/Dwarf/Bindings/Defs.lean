module

/-!
# Concrete DWARF scopes and local data objects

Inputs are resolved descriptions in one address space. An empty list of code
ranges means no instructions. Pass unresolved information as an error.
See [Bindings](../../../docs/ssa/dwarf/bindings.md) for the normalization contract.
-/

@[expose] public section
namespace Silmaril.Dwarf.Bindings

/-- Object identity and section-relative offset of a DIE in `.debug_info`. -/
structure DieId where
  object : Nat
  offset : Nat
  deriving DecidableEq, Repr

/-- Concrete DIE and resolved source entity. For a standalone definition they coincide. -/
structure Entity where
  die : DieId
  source : DieId
  deriving DecidableEq, Repr

structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

abbrev Span.Contains (s : Span) (pc : Nat) : Prop := s.lo ≤ pc ∧ pc < s.hi

abbrev Span.Disjoint (s t : Span) : Prop :=
  s.lo = s.hi ∨ t.lo = t.hi ∨ s.hi ≤ t.lo ∨ t.hi ≤ s.lo

/-- Resolved bounded entries, in producer order (§2.17.3). -/
abbrev Ranges := List Span

abbrev Ranges.Covers (rs : Ranges) (pc : Nat) : Prop := ∃ s ∈ rs, s.Contains pc

abbrev Ranges.Valid (rs : Ranges) : Prop :=
  (∀ s ∈ rs, s.lo ≤ s.hi) ∧ rs.Pairwise Span.Disjoint

/-- A sufficient containment check. Split a child that crosses adjacent parent entries. -/
abbrev Ranges.Fits (child parent : Ranges) : Prop :=
  ∀ s ∈ child, s.lo = s.hi ∨ ∃ t ∈ parent, t.lo ≤ s.lo ∧ s.hi ≤ t.hi

/-- Concrete ancestry within one machine function. -/
inductive Scope where
  | subprogram (fn : Entity) (code : Ranges)
  | lexical (parent : Scope) (die : DieId) (code : Ranges)
  | inlined (parent : Scope) (fn : Entity) (code : Ranges)
  deriving DecidableEq, Repr

def Scope.die : Scope → DieId
  | .subprogram fn _ | .inlined _ fn _ => fn.die
  | .lexical _ id _ => id

def Scope.code : Scope → Ranges
  | .subprogram _ rs | .lexical _ _ rs | .inlined _ _ rs => rs

def Scope.path (s : Scope) : List Scope :=
  match s with
  | .subprogram .. => [s]
  | .lexical parent .. | .inlined parent .. => s :: parent.path

/-- Concrete and source identities, innermost first, ending at the machine function. -/
def Scope.frames : Scope → List Entity
  | .subprogram fn _ => [fn]
  | .lexical parent .. => parent.frames
  | .inlined parent fn _ => fn :: parent.frames

abbrev Scope.Valid (s : Scope) : Prop :=
  (∀ p ∈ s.path, p.code.Valid) ∧
  s.path.Pairwise (fun child parent => child.die ≠ parent.die ∧ child.code.Fits parent.code)

abbrev Scope.Active (s : Scope) (pc : Nat) : Prop := ∀ p ∈ s.path, p.code.Covers pc

/-- DW_AT_start_scope after resolving any range list. -/
inductive StartScope where
  | whole
  | skip (bytes : Nat)
  | ranges (rs : Ranges)
  deriving DecidableEq, Repr

/-- Skip only a prefix of the first bounded entry. Preserve all later entries. -/
def StartScope.extent (start : StartScope) (parent : Ranges) : Ranges :=
  match start, parent with
  | .whole, _ => parent
  | .skip _, [] => []
  | .skip n, first :: rest => ⟨first.lo + n, first.hi⟩ :: rest
  | .ranges rs, _ => rs

abbrev StartScope.Valid (start : StartScope) (parent : Ranges) : Prop :=
  (parent ≠ [] ∨ start = .whole ∨ start = .ranges []) ∧
  (start.extent parent).Valid ∧ (start.extent parent).Fits parent

inductive DataKind where
  | variable | parameter | constant
  deriving DecidableEq, Repr

/-- A local definition. Attribute inheritance and storage recovery belong to the caller. -/
structure Binding where
  entity : Entity
  kind : DataKind
  name : Option String
  owner : Scope
  start : StartScope := .whole
  deriving DecidableEq, Repr

def Binding.Valid (b : Binding) : Prop :=
  b.owner.Valid ∧ b.entity.die ∉ b.owner.path.map Scope.die ∧ b.start.Valid b.owner.code

instance (b : Binding) : Decidable b.Valid := by unfold Binding.Valid; infer_instance

/-- A name query enumerates matches without imposing language-specific shadowing rules. -/
inductive Key where
  | instanceId (die : DieId)
  | source (id : DieId)
  | name (text : String)
  deriving DecidableEq, Repr

def Key.selects (k : Key) (b : Binding) : Bool :=
  match k with
  | .instanceId id => decide (b.entity.die = id)
  | .source id => decide (b.entity.source = id)
  | .name n => decide (n ≠ "" ∧ b.name = some n)

abbrev Binding.Matches (pc : Nat) (key : Key) (b : Binding) : Prop :=
  key.selects b = true ∧ (b.start.extent b.owner.code).Covers pc

/-- Missing entries, missing state and incomplete values have different meanings. -/
inductive Problem where
  | invalid | unsupported | absent | ambiguous | unavailable | incomplete | mismatch | conflict
  deriving DecidableEq, Repr

abbrev Result := Except Problem

variable {α : Type}

/-- Select only when the entire slice is available and has exactly one matching row. -/
def select (rows : Result (List α)) (valid : List α → Prop) [DecidablePred valid]
    (hit : α → Prop) [DecidablePred hit] : Result α := do
  let xs ← rows
  if ¬ valid xs then throw .invalid
  match xs.filter (fun x => decide (hit x)) with
  | [] => throw .absent
  | [x] => return x
  | _ => throw .ambiguous

/-- Concrete rows have distinct DIEs. Repeated ancestors must denote the same path. -/
abbrev Consistent (xs : List α) (id : α → DieId) (owner : α → Scope) : Prop :=
  xs.Pairwise fun a b =>
    id a ≠ id b ∧ id a ∉ (owner b).path.map Scope.die ∧ id b ∉ (owner a).path.map Scope.die ∧
    ∀ s ∈ (owner a).path, ∀ t ∈ (owner b).path, s.die = t.die → s = t

abbrev ValidBindings (xs : List Binding) : Prop :=
  (∀ b ∈ xs, b.Valid) ∧ Consistent xs (fun b => b.entity.die) Binding.owner

def lookup (rows : Result (List Binding)) (pc : Nat) (key : Key) : Result Binding :=
  select rows ValidBindings (Binding.Matches pc key)

/-- A unique member of the original slice, independent of enumeration order. -/
def Unique (xs : List α) (hit : α → Prop) (x : α) : Prop :=
  x ∈ xs ∧ hit x ∧ ∀ y ∈ xs, hit y → y = x

/-- Identity, logical stack and complete value for a single selected runtime activation. -/
structure Observation (α : Type) where
  frames : List Entity
  entity : Entity
  kind : DataKind
  value : α
  deriving DecidableEq, Repr

def Binding.observe (b : Binding) (v : α) : Observation α :=
  ⟨b.owner.frames, b.entity, b.kind, v⟩

/-- Both observations must be complete. Propagate the first failure unchanged. -/
def compareWith [DecidableEq α] (claim truth : Result α) : Result Unit := do
  let c ← claim
  let t ← truth
  if c = t then return () else throw .mismatch

/-- `recover` reads the debug description in this snapshot. `truth` comes from independent state. -/
def validate [DecidableEq α] (rows : Result (List Binding)) (pc : Nat) (key : Key)
    (recover : Binding → Result α) (truth : Result (Observation α)) : Result Unit := do
  let b ← lookup rows pc key
  let v ← recover b
  compareWith (.ok (b.observe v)) truth

/-- Snapshot correctness in the supplied slice, including all enclosing scopes. -/
def Correct (rows : Result (List Binding)) (pc : Nat) (key : Key)
    (recover : Binding → Result α) (truth : Result (Observation α)) : Prop :=
  ∃ xs b v, rows = .ok xs ∧ ValidBindings xs ∧ Unique xs (Binding.Matches pc key) b ∧
    b.owner.Active pc ∧ recover b = .ok v ∧ truth = .ok (b.observe v)

/-- Resolved DW_AT_call_origin. An indirect reference identifies a pointer, not its value. -/
inductive CallOrigin where
  | direct (callee : DieId)
  | indirect (pointer : DieId)
  | missing
  deriving DecidableEq, Repr

/-- DWARF 5 §3.4.1. Neither address is required or inferred from the other. -/
structure CallSite where
  die : DieId
  owner : Scope
  origin : CallOrigin
  callPc : Option Nat
  returnPc : Option Nat
  tailCall : Bool
  deriving DecidableEq, Repr

def CallSite.Valid (site : CallSite) : Prop :=
  site.owner.Valid ∧ site.die ∉ site.owner.path.map Scope.die ∧
  ∀ pc ∈ site.callPc.toList, site.owner.code.Covers pc

instance (site : CallSite) : Decidable site.Valid := by unfold CallSite.Valid; infer_instance

abbrev ValidCalls (xs : List CallSite) : Prop :=
  (∀ site ∈ xs, site.Valid) ∧ Consistent xs CallSite.die CallSite.owner

inductive CallKey where
  | instruction (pc : Nat)
  | returnAddress (pc : Nat)
  deriving DecidableEq, Repr

def CallKey.matches (key : CallKey) (site : CallSite) : Bool :=
  match key with
  | .instruction pc => decide (site.callPc = some pc)
  | .returnAddress pc => decide (site.returnPc = some pc)

/-- Search recorded addresses. Absence says nothing about calls with no recorded PC. -/
def lookupCall (rows : Result (List CallSite)) (key : CallKey) : Result CallSite :=
  select rows ValidCalls (fun site => key.matches site = true)

structure CallObservation where
  site : DieId
  frames : List Entity
  callee : DieId
  tailCall : Bool
  deriving DecidableEq, Repr

def CallSite.observe (site : CallSite) (target : DieId) : CallObservation :=
  ⟨site.die, site.owner.frames, target, site.tailCall⟩

/-- Check a direct transfer against an independently observed call for the queried address. -/
def validateCall (rows : Result (List CallSite)) (key : CallKey)
    (truth : Result CallObservation) : Result Unit := do
  let site ← lookupCall rows key
  match site.origin with
  | .direct target => compareWith (.ok (site.observe target)) truth
  | .indirect _ => throw .unsupported
  | .missing => throw .unavailable

def CorrectCall (rows : Result (List CallSite)) (key : CallKey)
    (truth : Result CallObservation) : Prop :=
  ∃ xs site target, rows = .ok xs ∧ ValidCalls xs ∧
    Unique xs (fun s => key.matches s = true) site ∧ site.origin = .direct target ∧
    truth = .ok (site.observe target)

/-- DWARF 4 and 5 §2.14 reserve zero. Some v5 producers use file zero
as in their zero-based line table. Select that interpretation explicitly. -/
inductive FilePolicy where
  | section214 | dwarf5Primary
  deriving DecidableEq, Repr

/-- Declaration of an entity or call at a concrete inline instance / call-site DIE. -/
inductive Anchor where
  | declaration (id : DieId)
  | call (id : DieId)
  deriving DecidableEq, Repr

/-- Missing line or column is represented by zero. Missing file is distinct from index zero. -/
structure Coordinates where
  anchor : Anchor
  file : Option Nat
  line : Nat
  column : Nat
  deriving DecidableEq, Repr

/-- `file` is a source identity independent of CU-local numbering. -/
structure SourcePoint (α : Type) where
  anchor : Anchor
  file : α
  line : Nat
  column : Option Nat
  deriving DecidableEq, Repr

/-- Use the file table of the unit that supplied the attributes, even after inheritance.
Line-only queries explicitly project away the column. -/
def Coordinates.resolve (c : Coordinates) (policy : FilePolicy) (files : Nat → Result α)
    (withColumn : Bool) : Result (SourcePoint α) := do
  let some n := c.file | throw .incomplete
  if n = 0 ∧ policy = .section214 then throw .incomplete
  if c.line = 0 ∨ (withColumn = true ∧ c.column = 0) then throw .incomplete
  let file ← files n
  return ⟨c.anchor, file, c.line, if withColumn then some c.column else none⟩

/-- Exact attribution at the requested precision. -/
def Coordinates.Denotes (c : Coordinates) (policy : FilePolicy) (files : Nat → Result α)
    (withColumn : Bool) (p : SourcePoint α) : Prop :=
  (∃ n, c.file = some n ∧ (n ≠ 0 ∨ policy = .dwarf5Primary) ∧ files n = .ok p.file) ∧
  c.anchor = p.anchor ∧ c.line ≠ 0 ∧ c.line = p.line ∧
  (if withColumn then c.column ≠ 0 ∧ p.column = some c.column else p.column = none)

end Silmaril.Dwarf.Bindings
end
