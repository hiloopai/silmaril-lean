module

public import Silmaril.Dwarf.Info.GnuViews.Defs
public import Silmaril.Dwarf.Location.GnuViews.Defs

/-! # GNU DWARF 5 locations from complete relocated sections -/

@[expose] public section

namespace Silmaril.Dwarf.Location.GnuClient

open Wire (Cursor)

/-- The owner and both section offsets travel together, even when
physical packet order differs from DIE order. -/
structure Claim where
  die : Info.Die
  views : Nat
  listPos : Nat
  deriving DecidableEq, Repr

def Claim.pair (r : Claim) : Info.GnuViews.Pair := .locations r.views r.listPos

def Declared (u : Info.DebugUnit) (r : Claim) : Prop :=
  r.die ∈ u.entries ∧ r.die.attribute 0x2137 = some r.pair.source ∧
    Info.GnuViews.Applies u.header r.die r.pair.source r.pair

def claim (h : Info.Header) (d : Info.Die) : Option Claim := do
  let a ← d.attribute 0x2137
  let .locations v l ← Info.GnuViews.project h d a | none
  return ⟨d, v, l⟩

def claims (u : Info.DebugUnit) : List Claim :=
  (u.entries.filterMap (claim u.header)).mergeSort (fun a b => a.views ≤ b.views)

structure Binding where
  owner : Claim
  locals : GnuViews.Locals

/-- No caller-supplied list boundaries. Every byte of the payload
belongs to exactly one adjacent view stream and terminated list. -/
inductive Layout (ctx : Context) (low : Nat) : Cursor → List Binding → Prop
  | done {c} (endPos : c.pos = c.limit) : Layout ctx low c []
  | packet {c next b bs} (start : c.pos = b.owner.views)
      (body : GnuViews.Packet ctx (some low) c b.owner.listPos b.locals next)
      (tail : Layout ctx low next bs) : Layout ctx low c (b :: bs)

inductive Error where
  | info (cause : Info.Error)
  | views (cause : GnuViews.Error)
  | profile | missingLists | badStart | trailingBytes
  deriving Repr, DecidableEq

def walk (ctx : Context) (low : Nat) (c : Cursor) : List Claim → Except Error (List Binding)
  | [] => if c.pos = c.limit then .ok [] else .error .trailingBytes
  | r :: rs => do
    if c.pos ≠ r.views then throw .badStart
    let (ls, next) ← (GnuViews.packet ctx (some low) c r.listPos).mapError .views
    return ⟨r, ls⟩ :: (← walk ctx low next rs)

/-- Ordinary CU with a direct low PC. No external address or type resolver. -/
def context (size : Size) : Context := { version := .v5, size }

def Supported (u : Info.DebugUnit) (size : Size) (low : Nat) : Prop :=
  u.header.version = .v5 ∧ u.header.kind = .compile ∧
    size ∈ [Size.word, .double] ∧ u.header.addressSize = size.bytes ∧
    u.root.attribute 0x11 = some ⟨0x11, 0x01, .unsigned low⟩ ∧ low < size.modulus

instance (u size low) : Decidable (Supported u size low) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

structure Index where
  unit : Info.DebugUnit
  bindings : List Binding

/-- Structural evidence only. The two Info traversals and the list
contribution begin at section offset zero and exhaust the supplied bytes. -/
def Complete (src : Info.Sections) (obj : Nat) (idx : Index) : Prop :=
  ∃ tables data size low t next,
    Info.Traversal.Complete .gnuViews .little src obj .info ⟨tables, [idx.unit]⟩ ∧
    Info.GnuViews.Applicable [idx.unit] ∧ src .loclists = some data ∧
    Supported idx.unit size low ∧
    RangeLists.Header (context size) .locations (.ofBytes data) t next ∧
    t.format = idx.unit.header.format ∧ t.offsets.remaining = 0 ∧ next.pos = data.size ∧
    Layout (context size) low t.lists idx.bindings ∧
    ∀ r, r ∈ idx.bindings.map Binding.owner ↔ Declared idx.unit r

/-- Single CU, single contribution, paired lists only. Gaps, aliases,
unreferenced payloads and offsets into other packets fail closed. -/
def decode (src : Info.Sections) (obj : Nat) : Except Error Index := do
  let idx ← (Info.GnuViews.decode .little src obj .info).mapError .info
  let [u] := idx.units | throw .profile
  let some data := src .loclists | throw .missingLists
  let size := if u.header.addressSize = 4 then Size.word else Size.double
  let some ⟨_, _, .unsigned low⟩ := u.root.attribute 0x11 | throw .profile
  unless Supported u size low do throw .profile
  let (t, next) ← (readTable (context size) .locations (.ofBytes data)).mapError
    (fun err => Error.views (.decode err))
  if t.format ≠ u.header.format ∨ t.offsets.remaining ≠ 0 ∨ next.pos ≠ data.size then
    throw .profile
  return ⟨u, ← walk (context size) low t.lists (claims u)⟩

/-- Absolute start in .debug_info. A successful lookup identifies a
producer claim. Use locals.check with an independent expected value. -/
def Index.lookup (idx : Index) (pos : Nat) : Option Binding :=
  idx.bindings.find? (fun b => b.owner.die.pos == pos)

/-- The list-side reader's prefix is now a conclusion. The DIE record
and both offsets are identified in the same object's section bytes. -/
def Linked (src : Info.Sections) (obj : Nat) (u : Info.DebugUnit) (pos : Nat)
    (b : Binding) : Prop :=
  Declared u b.owner ∧ ∃ tables data size low prior rest,
    let ix : Info.Traversal.Index := ⟨tables, [u]⟩
    Info.Traversal.Complete .gnuViews .little src obj .info ix ∧
    ix.atStart pos = some (.event u.header.id (.entry b.owner.die)) ∧
    src .loclists = some data ∧ Supported u size low ∧
    GnuViews.Bound
      { ctx := context size, format := u.header.format, src := .ofBytes data,
        views := ⟨.loclists, b.owner.views⟩, locations := ⟨.loclists, b.owner.listPos⟩,
        initial := some low, prior } b.locals rest

end Silmaril.Dwarf.Location.GnuClient
