module

public import Silmaril.Machine.BPF.Core.Access
public import Silmaril.Machine.BPF.ISA.Types

/-! # Relocation calculation for one local and one target BTF -/

@[expose] public section
namespace Silmaril.Machine.BPF.Core
open BTF

structure Profile where
  endian : ISA.Endian := .little
  target32 : Bool := false
  deriving DecidableEq, Repr

def Profile.ptrBytes (p : Profile) : Nat := if p.target32 then 4 else 8

def missingPoisons : CoreKind → Bool
  | .fieldByteOffset | .fieldByteSize | .fieldSigned | .fieldLshiftU64
  | .fieldRshiftU64 | .enumvalValue => true
  | _ => false

def fieldValue (g : Graph) (ptr : Nat) (endian : ISA.Endian)
    (k : CoreKind) (loc : Location) : Result Value := do
  if k == .fieldExists then return { val := 1 }
  if loc.member.isNone && k != .fieldByteOffset && k != .fieldByteSize then
    throw .unsupportedAccess
  let id ← strip g loc.typeId
  let t ← node g id
  let size ← objectSize g ptr id
  let bits := (loc.member.map Member.bitfieldSize).getD 0
  let plain := bits == 0
  let w ← if plain then pure ⟨loc.bitOffset / 8, size, 8 * size⟩
          else bitWindow loc.bitOffset bits size
  match k with
  | .fieldByteOffset =>
    if !plain then return { val := w.byteOff, validate := false }
    let sz ← elementSize g ptr 32 id
    return { val := w.byteOff, size := sz, resize := resizeKind t.kind }
  | .fieldByteSize => return { val := w.byteSize, validate := plain }
  | .fieldSigned => return { val := (isSigned t.kind).toNat }
  | .fieldLshiftU64 | .fieldRshiftU64 =>
    let pos := loc.bitOffset - 8 * w.byteOff
    if w.bitSize == 0 || w.byteSize > 8 || pos + w.bitSize > 8 * w.byteSize then
      throw .badBitfield
    if k == .fieldRshiftU64 then return { val := 64 - w.bitSize }
    let shift := match endian with
      | .little => 64 - (pos + w.bitSize)
      | .big => 8 * (8 - w.byteSize) + pos
    return { val := shift, validate := plain }
  | _ => throw .badKind

def typeValue (g : Graph) (ptr root : Nat) : CoreKind → Result Value
  | .typeIdTarget | .typeIdLocal => .ok { val := root, validate := false }
  | .typeExists | .typeMatches => .ok { val := 1 }
  | .typeSize => do return { val := ← objectSize g ptr root }
  | _ => .error .badKind

/-- Linux btf_enum.val is s32 even for unflagged enums. ENUM64 carries raw bits. -/
def enumValue (kind : Kind) (e : Enumerator) (k : CoreKind) : Value :=
  if k == .enumvalExists then { val := 1 }
  else match kind with
    | .enum_ .. => { val := ((BitVec.ofNat 32 e.value).signExtend 64).toNat }
    | _ => { val := e.value }

inductive Spec where
  | ty
  | enumerator (name : Symbol)
  | field (spec : FieldSpec)
  deriving DecidableEq, Repr

/-- Decode and evaluate the *local* access, even when the target is absent. -/
def prepare (src : Graph) (p : Profile) (r : CoreRelo) : Result (Spec × Value) := do
  let root ← node src r.typeId
  let n ← nameAt src root.nameOff
  if r.kind != .typeIdLocal && n.isEmpty then throw .anonymousRoot
  let access ← nameAt src r.accessStrOff
  match r.kind with
  | .typeIdLocal | .typeIdTarget | .typeExists | .typeSize | .typeMatches =>
    if access != [48] then throw .badAccess
    return (.ty, ← typeValue src 8 r.typeId r.kind)
  | .enumvalExists | .enumvalValue =>
    let [i] ← parseIndices access | throw .badAccess
    let t ← node src (← strip src r.typeId)
    let es ← requireSome .badAccess (variants? t.kind)
    let e ← requireSome .badAccess es[i]?
    return (.enumerator (← nameAt src e.nameOff), enumValue t.kind e r.kind)
  | _ =>
    let s ← localField src 8 r.typeId (← parseIndices access)
    return (.field s, ← fieldValue src 8 p.endian r.kind s.loc)

def matchCandidate (src dst : Graph) (p : Profile) (r : CoreRelo)
    (spec : Spec) (id : TypeId) : Result (Option Hit) := do
  match spec with
  | .ty =>
    if !(← compareTypes src dst (r.kind == .typeMatches) 32 false r.typeId id) then
      return none
    return some ⟨id, 0, ← typeValue dst p.ptrBytes id r.kind⟩
  | .enumerator name =>
    let t ← node dst (← strip dst id)
    let some es := variants? t.kind | return none
    for e in es do
      if essential name == essential (← nameAt dst e.nameOff) then
        return some ⟨id, 0, enumValue t.kind e r.kind⟩
    return none
  | .field s =>
    let some loc ← targetField src dst p.ptrBytes id s | return none
    return some ⟨id, loc.bitOffset, ← fieldValue dst p.ptrBytes p.endian r.kind loc⟩

/-- Optional previously narrowed pool for this root and these same graphs.
TYPE_ID_LOCAL bypasses target discovery and preserves the pool. -/
def resolve (src dst : Graph) (p : Profile) (r : CoreRelo)
    (prior : Option (List TypeId) := none) : Result Resolution := do
  let (spec, original) ← prepare src p r
  if r.kind == .typeIdLocal then
    return ⟨⟨original, original, false⟩, prior.getD []⟩
  let pool ← match prior with
    | some ids => pure ids
    | none => candidates src dst r.typeId
  let hits ← pool.filterMapM (matchCandidate src dst p r spec)
  select pool original (missingPoisons r.kind) hits

end Silmaril.Machine.BPF.Core
