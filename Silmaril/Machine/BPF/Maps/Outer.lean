module

public import Silmaril.Machine.BPF.Maps.Model

/-! One level of map-in-map references. FD, stable kernel ID and
helper-visible reference have distinct roles. -/

@[expose] public section

namespace Silmaril.Machine.BPF.Maps

structure MapRef where
  id : UInt32
  spec : Spec
  deriving DecidableEq, Repr

/-- Inner templates in the plain-value profile have no special BTF record
and no INNER_MAP flag. Only ordinary ARRAY requires equal capacity here. -/
def Spec.acceptsInner (template candidate : Spec) : Bool :=
  template.kind == candidate.kind && template.keySize == candidate.keySize &&
  template.valueSize == candidate.valueSize && template.flags == candidate.flags &&
  (template.kind != .array || template.maxEntries == candidate.maxEntries)

structure Outer where
  spec : Spec
  template : Spec
  table : Table MapRef := []
  deriving DecidableEq, Repr

def Outer.initial (s template : Spec) : Result Outer := do
  if s.kind != .arrayOfMaps && s.kind != .hashOfMaps then throw .outside
  if s.flags != 0 then throw .outside
  if s.keySize == 0 || s.valueSize != 4 || s.maxEntries == 0 ||
     (s.kind == .arrayOfMaps && s.keySize != 4) then throw .invalid
  template.check
  return { spec := s, template }

def Btf.MapDecl.initialOuter (d : Btf.MapDecl) : Result Outer := do
  let some inner := d.inner | throw .outside
  if d.outer.mapExtra != 0 || inner.mapExtra != 0 then throw .outside
  Outer.initial d.outer.spec inner.spec

/-- The directory supplies already-created inner maps. -/
abbrev Directory := UInt32 → Option MapRef

/-- The template FD selects metadata. It does not install an entry. -/
def Create.initialOuter (c : Create) (resolve : Directory) : Result Outer := do
  let some s := c.fields.spec | throw .outside
  if c.hasExtensions || c.btfFd != 0 || c.keyId != 0 || c.valueId != 0 then throw .outside
  let some ref := resolve c.innerMapFd | throw .badFd
  Outer.initial s ref.spec

namespace Outer

def lookup (m : Outer) (key : Bytes) : Option MapRef := Table.get m.table key

def lookupId (m : Outer) (key : Bytes) : Result Bytes :=
  match m.lookup key with
  | some ref => .ok (u32 ref.id)
  | none => .error .noent

def update (m : Outer) (resolve : Directory) (key : Bytes) (fd : UInt32)
    (flags : UInt64) : Result Outer := do
  if key.length != m.spec.keySize.toNat then throw .outside
  if m.spec.kind == .arrayOfMaps then
    if flags != anyFlag then throw .invalid
    if unsigned key >= m.spec.maxEntries.toNat then throw .tooBig
  let some ref := resolve fd | throw .badFd
  if !m.template.acceptsInner ref.spec then throw .invalid
  if m.spec.kind == .hashOfMaps then
    hashCheck (m.lookup key).isSome m.table.length m.spec.maxEntries.toNat flags
  return { m with table := Table.put m.table key ref }

def delete (m : Outer) (key : Bytes) : Result Outer := do
  if key.length != m.spec.keySize.toNat then throw .outside
  if m.spec.kind == .arrayOfMaps && unsigned key >= m.spec.maxEntries.toNat then throw .tooBig
  if (m.lookup key).isNone then throw .noent
  return { m with table := Table.remove m.table key }

end Outer
end Silmaril.Machine.BPF.Maps
