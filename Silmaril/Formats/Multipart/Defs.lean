module

public import Lean.Data.Name

/-! A format-independent address and layout for separately importable data pages. -/

@[expose] public section

namespace Silmaril.Formats.Multipart

/-- Zero-based octet boundary in the wire source. -/
structure ByteOffset where
  value : Nat
  deriving DecidableEq, Repr

/-- Zero-based item ordinal under the root's framing convention. -/
structure ItemIndex where
  value : Nat
  deriving DecidableEq, Repr

/-- Half-open wire range, measured in octets. -/
structure WireSpan where
  start : ByteOffset
  length : Nat
  deriving DecidableEq, Repr

def WireSpan.stop (span : WireSpan) : ByteOffset := ⟨span.start.value + span.length⟩

structure VersionedName where
  name : String
  version : Nat
  deriving DecidableEq, Repr

structure DigestId where
  algorithm : String
  hex : String
  deriving DecidableEq, Repr

/-- A source address and optional digest identifier, independent of evidence about its bytes. -/
structure SourceId where
  locator : String
  byteCount : Nat
  digest : Option DigestId
  deriving DecidableEq, Repr

structure Group where
  ordinal : Nat
  firstItem : ItemIndex
  itemCount : Nat
  wire : WireSpan
  deriving DecidableEq, Repr

/-- A planned group and its explicit Lean import address. -/
structure GroupRef where
  group : Group
  moduleName : Lean.Name
  deriving DecidableEq, Repr

structure Limits where
  maxItems : Nat
  maxWireBytes : Nat
  deriving DecidableEq, Repr

structure Manifest where
  schema : VersionedName
  root : Lean.Name
  format : VersionedName
  parser : VersionedName
  source : SourceId
  limits : Limits
  groups : List GroupRef
  deriving DecidableEq, Repr

def schemaV1 : VersionedName := ⟨"silmaril.multipart", 1⟩

inductive PlanError where
  | zeroLimit
  | itemSize (item : ItemIndex) (wireBytes : Nat)
  deriving DecidableEq, Repr

/-- Greedily pack consecutive nonempty wire items from offset zero. Both limits apply to
each group; an item that cannot fit in a group on its own is rejected. -/
def plan (limits : Limits) (wireLengths : List Nat) : Except PlanError (List Group) :=
  if limits.maxItems == 0 || limits.maxWireBytes == 0 then .error .zeroLimit
  else go wireLengths ⟨0, ⟨0⟩, 0, ⟨⟨0⟩, 0⟩⟩ []
where
  go (lengths : List Nat) (group : Group) (doneRev : List Group) : Except PlanError (List Group) :=
    match lengths with
    | [] => .ok (if group.itemCount == 0 then doneRev.reverse else (group :: doneRev).reverse)
    | length :: rest =>
      let item : ItemIndex := ⟨group.firstItem.value + group.itemCount⟩
      if length == 0 || length > limits.maxWireBytes then .error (.itemSize item length)
      else if group.itemCount == limits.maxItems ||
          group.wire.length + length > limits.maxWireBytes then
        let next : Group := ⟨group.ordinal + 1, item, 1, ⟨group.wire.stop, length⟩⟩
        go rest next (group :: doneRev)
      else
        let extended := { group with
          itemCount := group.itemCount + 1
          wire := { group.wire with length := group.wire.length + length } }
        go rest extended doneRev

end Silmaril.Formats.Multipart
