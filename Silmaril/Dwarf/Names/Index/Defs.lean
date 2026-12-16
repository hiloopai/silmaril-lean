module

public import Silmaril.Dwarf.Names.Index.Grammar
public import Silmaril.Dwarf.Names.Defs
public import Silmaril.Dwarf.Names.Folding.Defs
public import Silmaril.Dwarf.Info.Schema

/-! # DWARF 4 public sets and DWARF 5 name indexes (§§6.1.1 and 7.19) -/

@[expose] public section
namespace Silmaril.Dwarf.Names.Index
open Wire

def requireThat (ok : Bool) (err : Issue) : Rule Unit :=
  if ok then pure () else .fail err

structure PublicSet where
  format : Format
  unit : Nat
  size : Nat
  symbols : List Symbol
  deriving DecidableEq, Repr

def publicBody (e : Endian) (f : Format) : Rule PublicSet := do
  requireThat ((← .fixed e 2) == 2) (.unsupported "public set version")
  let unit ← .fixed e f.offsetSize
  let size ← .fixed e f.offsetSize
  let symbols ← Rule.series do
    let pos ← .fixed e f.offsetSize
    if pos == 0 then return none
    requireThat (pos < size) (.malformed "public DIE outside CU")
    let name ← .cstring
    return some (Symbol.mk name unit pos)
  return ⟨f, unit, size, symbols⟩

/-- Both .debug_pubnames and .debug_pubtypes use version 2 headers. -/
def readPublic (e : Endian) : Parser PublicSet := (framed e (publicBody e)).parser

/-- A foreign TU has a signature and may have a CU giving the object's location. -/
inductive UnitRef where
  | cu (start : Nat)
  | tu (start : Nat)
  | foreign (signature : Nat) (hint : Option Nat)
  deriving DecidableEq, Repr

inductive Parent where
  | absent
  | unindexed
  | entry (poolOffset : Nat)
  deriving DecidableEq, Repr

structure Entry where
  pos : Nat
  stop : Nat
  tag : Nat
  owner : UnitRef
  die : Nat
  parent : Parent
  typeHash : Option Nat
  deriving DecidableEq, Repr

structure Units where
  cu : List Nat
  tu : List Nat
  foreign : List Nat
  deriving DecidableEq, Repr

/-- TU indexes continue across the local and foreign arrays. CU indexes
start at zero. Only a single CU may be implicit. -/
def Units.owner (u : Units) (cu tu : Option Nat) : Option UnitRef := do
  let hint ← match cu with
    | some i => some <$> u.cu[i]?
    | none => pure (if u.cu.length == 1 then u.cu.head? else none)
  match tu with
  | none => return .cu (← hint)
  | some i =>
    if i < u.tu.length then
      guard cu.isNone
      return .tu (← u.tu[i]?)
    return .foreign (← u.foreign[i - u.tu.length]?) hint

structure Group where
  name : List UInt8
  stringOffset : Nat
  start : Nat
  stop : Nat
  entries : List Entry
  deriving DecidableEq, Repr

structure Table where
  format : Format
  units : Units
  augmentation : List UInt8
  buckets : List Nat
  hashes : List Nat
  poolOrigin : Nat
  groups : List Group
  nameless : List Entry
  deriving DecidableEq, Repr

/-- All matches, including ambiguous names. The original spelling is significant. -/
def Table.lookup (t : Table) (name : List UInt8) : List Entry :=
  (t.groups.filter (·.name == name)).flatMap Group.entries

inductive Profile where
  | standard | llvm
  deriving DecidableEq, Repr

structure Spec where
  attr : Nat
  form : Nat
  deriving DecidableEq, Repr

structure Abbrev where
  code : Nat
  tag : Nat
  specs : List Spec
  deriving DecidableEq, Repr

/-- DWARF 5 §7.19. References here denote *unit-relative* offsets.
LLVM0700 additionally emits ref4/ref8 and flag_present for parents. -/
def allowed (llvm : Bool) (s : Spec) : Bool :=
  let constant := [0x05, 0x06, 0x07, 0x0b, 0x0d, 0x0f, 0x1e].contains s.form
  match s.attr with
  | 1 | 2 => constant
  | 3 => [0x11, 0x12, 0x13, 0x14, 0x15].contains s.form
  | 4 => constant || (llvm && [0x13, 0x14, 0x19].contains s.form)
  | 5 => s.form == 0x07
  | _ => false

def specification (llvm : Bool) : Rule (Option Spec) := do
  let attr ← .unsigned
  let form ← .unsigned
  if attr == 0 && form == 0 then return none
  requireThat (attr != 0 && form != 0) (.malformed "half abbreviation terminator")
  let s := Spec.mk attr form
  requireThat (allowed llvm s) (.unsupported "index attribute or form")
  return some s

/-- Codes are ULEBs. Both the abbreviation and entry-list end markers
occupy a single zero byte. -/
def code : Rule Nat := do
  let begin ← .here
  let v ← .unsigned
  let stop ← .here
  requireThat (v != 0 || stop.pos == begin.pos + 1) (.malformed "padded terminator")
  return v

def abbreviation (llvm : Bool) : Rule (Option Abbrev) := do
  let id ← code
  if id == 0 then return none
  let tag ← .unsigned
  requireThat (Info.knownTag .v5 tag) (.unsupported "index tag")
  let specs ← .series (specification llvm)
  let attrs := specs.map Spec.attr
  requireThat (decide attrs.Nodup) (.malformed "duplicate index attribute")
  requireThat (attrs.contains 3) (.unsupported "missing DIE offset")
  return some ⟨id, tag, specs⟩

def value (e : Endian) : Nat → Rule Nat
  | 0x0b | 0x11 => .fixed e 1
  | 0x05 | 0x12 => .fixed e 2
  | 0x06 | 0x13 => .fixed e 4
  | 0x07 | 0x14 => .fixed e 8
  | 0x1e => .fixed e 16
  | 0x0f | 0x15 => .unsigned
  | 0x0d => do
    let x ← .signed
    requireThat (0 ≤ x) (.malformed "negative index or offset")
    return x.toNat
  | 0x19 => pure 1
  | _ => .fail (.unsupported "index form")

structure Values where
  cu : Option Nat := none
  tu : Option Nat := none
  die : Option Nat := none
  parent : Parent := .absent
  typeHash : Option Nat := none

def values (e : Endian) (v : Values) : List Spec → Rule Values
  | [] => pure v
  | s :: ss => do
    let x ← value e s.form
    let next ← match s.attr with
      | 1 => pure { v with cu := some x }
      | 2 => pure { v with tu := some x }
      | 3 => pure { v with die := some x }
      | 4 => pure { v with parent := if s.form == 0x19 then .unindexed else .entry x }
      | 5 => pure { v with typeHash := some x }
      | _ => Rule.fail (.unsupported "index attribute")
    values e next ss

def entry (e : Endian) (u : Units) (table : List Abbrev) (origin : Nat) : Rule (Option Entry) := do
  let c ← .here
  let id ← code
  if id == 0 then return none
  let some a := table.find? (·.code == id) | .fail (.malformed "unknown index abbreviation")
  let v ← values e {} a.specs
  let some ref := u.owner v.cu v.tu | .fail (.malformed "invalid unit index")
  let some die := v.die | .fail (.unsupported "missing DIE offset")
  requireThat (die != 0) (.malformed "null DIE offset")
  let d ← .here
  return some ⟨c.pos - origin, d.pos - origin, a.tag, ref, die, v.parent, v.typeHash⟩

/-- Consume count fields without constructing a count-sized array in
advance. An oversized count fails at the boundary of the contribution. -/
def array (e : Endian) (w : Nat) (acc : List Nat) : Nat → Rule (List Nat)
  | 0 => pure acc.reverse
  | n + 1 => do
    let v ← .fixed e w
    array e w (v :: acc) n

/-- Interpret i relative to this slice, retaining the absolute section coordinates. -/
def atOffset (s : Cursor) (i : Nat) : Rule Cursor := do
  requireThat (i < s.remaining) (.field .badOffset)
  let (_, rest) ← .within s (.slice i)
  return rest

def groups (e : Endian) (str pool : Cursor) (u : Units) (table : List Abbrev)
    (acc : List Group) : List Nat → List Nat → Rule (List Group)
  | [], [] => pure acc.reverse
  | i :: is, j :: js => do
    let src ← atOffset str i
    let (name, _) ← .within src .cstring
    let start ← atOffset pool j
    let (items, stop) ← .within start (.series (entry e u table pool.pos))
    requireThat (!items.isEmpty) (.malformed "empty name series")
    groups e str pool u table (⟨name, i, j, stop.pos - pool.pos, items⟩ :: acc) is js
  | _, _ => .fail (.malformed "mismatched offset arrays")

def Table.entries (t : Table) : List Entry := t.groups.flatMap Group.entries ++ t.nameless

def Entry.parentOffset? (x : Entry) : Option Nat :=
  match x.parent with
  | .entry pos => some pos
  | _ => none

/-- Discover a nameless entry only from a numeric parent. Record each
start once. Disjointness below rules out pointers into live operands. -/
def parents (e : Endian) (pool : Cursor) (table : List Abbrev) (t : Table) (fuel : Nat) :
    Rule Table :=
  let es := t.entries
  let missing := (es.filterMap Entry.parentOffset?).find? fun p => !es.any (·.pos == p)
  match missing with
  | none => pure t
  | some p => match fuel with
    | 0 => .fail (.malformed "too many parent entries")
    | k + 1 => do
      let start ← atOffset pool p
      let (some x, _) ← .within start (entry e t.units table pool.pos)
        | .fail (.malformed "parent is a terminator")
      parents e pool table { t with nameless := x :: t.nameless } k

/-- One-based positions in a bucket. Bucket groups need not be sorted. -/
def slots (hs : List Nat) (count bucket : Nat) : List Nat :=
  (hs.zipIdx 1).filterMap fun (h, i) => if h % count == bucket then some i else none

def BucketValid (hs : List Nat) (n : Nat) (p : Nat × Nat) : Prop :=
  let xs := slots hs n p.2
  if p.1 = 0 then xs = [] else xs ≠ [] ∧ xs = List.range' p.1 xs.length
  deriving Decidable

def Table.HashValid (t : Table) : Prop :=
  if t.buckets = [] then t.hashes = []
  else t.hashes.map some = t.groups.map (fun g => Folding.hash? g.name) ∧
    ∀ p ∈ t.buckets.zipIdx, BucketValid t.hashes t.buckets.length p
  deriving Decidable

/-- Include each named series terminator in the occupied range. -/
def Table.spans (t : Table) : List (Nat × Nat) :=
  t.groups.map (fun g => (g.start, g.stop)) ++ t.nameless.map (fun x => (x.pos, x.stop))

def Table.Valid (t : Table) : Prop :=
  t.HashValid ∧
  t.spans.Pairwise (fun a b => a.2 ≤ b.1 ∨ b.2 ≤ a.1) ∧
  (t.entries.map Entry.pos).Nodup ∧
  ∀ p ∈ t.entries.filterMap Entry.parentOffset?, p ∈ t.entries.map Entry.pos

instance (t : Table) : Decidable t.Valid := by
  unfold Table.Valid
  infer_instance

/-- A contribution body, using a selected string pool from the same object. -/
def body (e : Endian) (str : ByteArray) (profile : Profile) (f : Format) : Rule Table := do
  requireThat ((← .fixed e 2) == 5) (.unsupported "name index version")
  requireThat ((← .fixed e 2) == 0) (.malformed "header padding")
  let cu ← .fixed e 4
  let tu ← .fixed e 4
  let foreign ← .fixed e 4
  requireThat (cu != 0) (.malformed "empty CU list")
  let buckets ← .fixed e 4
  let count ← .fixed e 4
  let size ← .fixed e 4
  let augSize ← .fixed e 4
  requireThat (augSize % 4 == 0) (.malformed "augmentation size")
  let aug ← .slice augSize
  let llvm := profile == .llvm && aug.bytes == "LLVM0700".toUTF8.data.toList
  requireThat (augSize == 0 || llvm) (.unsupported "name index augmentation")
  let w := f.offsetSize
  let u := Units.mk (← array e w [] cu) (← array e w [] tu) (← array e 8 [] foreign)
  let heads ← array e 4 [] buckets
  let hashes ← array e 4 [] (if buckets == 0 then 0 else count)
  let names ← array e w [] count
  let starts ← array e w [] count
  let abbrevs ← .slice size
  let (layouts, _) ← .within abbrevs (.series (abbreviation llvm))
  requireThat (decide (layouts.map Abbrev.code).Nodup) (.malformed "duplicate index code")
  let pool ← .slice (← .here).remaining
  let gs ← groups e (.ofBytes str) pool u layouts [] names starts
  requireThat (buckets == 0 || gs.all (fun g => (String.fromUTF8? ⟨g.name.toArray⟩).isSome))
    (.unsupported "non-UTF-8 hashed name")
  parents e pool layouts ⟨f, u, aug.bytes, heads, hashes, pool.pos, gs, []⟩ pool.remaining

/-- Full sliced grammar plus disjoint entry groups, known parent starts
and exact hash and bucket arrays. DIE linkage is a separate obligation. -/
def Encodes (e : Endian) (str : ByteArray) (profile : Profile) (c : Cursor)
    (t : Table) (rest : Cursor) : Prop :=
  t.Valid ∧ ∃ f n mid payload stop, LengthFields e f c n mid ∧ Partition mid payload rest n ∧
    (body e str profile f).encodes payload t stop ∧ stop.pos = stop.limit

def read (e : Endian) (str : ByteArray) (profile : Profile := .standard) : Parser Table := fun c =>
  match (framed e (body e str profile)).parser.run c with
  | .error err => .error err
  | .ok (t, d) =>
    if t.Valid then .ok (t, d) else .error (.malformed "name index hashes or pool layout")

end Silmaril.Dwarf.Names.Index
end
