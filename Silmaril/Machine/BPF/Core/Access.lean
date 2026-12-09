module

public import Silmaril.Machine.BPF.Core.Types

/-! # Translating a local index path to a target field

The raw path counts anonymous aggregates. The portable path records just named
members and subscripts. There is no implicit dereference along the path.
-/

@[expose] public section
namespace Silmaril.Machine.BPF.Core
open BTF

inductive Step where
  | field (name : Symbol) (typeId : TypeId)
  | index (i : Nat)
  deriving DecidableEq, Repr

structure Location where
  typeId : TypeId
  bitOffset : Nat
  raw : List Nat
  member : Option Member := none
  lastNamed : Bool := false
  deriving DecidableEq, Repr

structure FieldSpec where
  rootIndex : Nat
  steps : List Step
  loc : Location
  deriving DecidableEq, Repr

def checked (loc : Location) : Result Location :=
  if loc.raw.length > 64 then .error .tooDeep
  else if loc.bitOffset > 0xffffffff then .error .tooLarge
  else .ok loc

def startField (g : Graph) (ptr root i : Nat) : Result Location := do
  let t ← strip g root
  let size ← objectSize g ptr t
  checked { typeId := t, bitOffset := i * size * 8, raw := [i] }

def enterMember (atLoc : Location) (m : Member) (i count : Nat) : Result Location :=
  checked { typeId := m.typeId, bitOffset := atLoc.bitOffset + m.bitOffset,
            raw := atLoc.raw ++ [i], member := some m,
            lastNamed := m.nameOff != 0 && i + 1 == count }

/-- A zero-length array reached through the final named member may be flexible. -/
def subscript (g : Graph) (ptr : Nat) (loc : Location) (i : Nat) :
    Result (Option Location) := do
  let t ← node g (← strip g loc.typeId)
  let .array elem _ n := t.kind | return none
  if i ≥ n && !(n == 0 && loc.lastNamed) then return none
  let id ← strip g elem
  let size ← objectSize g ptr id
  return some (← checked { typeId := id, raw := loc.raw ++ [i],
                           bitOffset := loc.bitOffset + i * size * 8 })

def localField (g : Graph) (ptr root : Nat) (indices : List Nat) : Result FieldSpec := do
  let i :: rest := indices | throw .badAccess
  let first ← startField g ptr root i
  rest.foldlM (fun spec j => do
    let t ← node g (← strip g spec.loc.typeId)
    match members? t.kind with
    | some ms =>
      let m ← requireSome .badAccess ms[j]?
      let loc ← enterMember spec.loc m j ms.length
      if m.nameOff == 0 then
        let nested ← node g (← strip g m.typeId)
        if (members? nested.kind).isNone || loc.raw.length == indices.length then
          throw .unsupportedAccess
        return { spec with loc }
      let name ← nameAt g m.nameOff
      if name.isEmpty then throw .badString
      return { spec with loc, steps := spec.steps ++ [.field name m.typeId] }
    | none =>
      let loc ← requireSome .badAccess (← subscript g ptr spec.loc j)
      return { spec with loc, steps := spec.steps ++ [.index j] })
    { rootIndex := i, steps := [], loc := first }

/-- Depth-first anonymous embedding search. Field names compare literally. -/
def findMember (src dst : Graph) (name : Symbol) (id : TypeId) :
    Nat → Location → Result (Option Location)
  | 0, _ => .error .tooDeep
  | fuel + 1, loc => do
    let t ← node dst (← strip dst loc.typeId)
    let some ms := members? t.kind | return none
    for (m, j) in ms.zipIdx do
      let n ← nameAt dst m.nameOff
      if n.isEmpty then
        let sub ← enterMember loc m j ms.length
        if let some hit ← findMember src dst name id fuel sub then return some hit
      else if n == name then
        if !(← fieldsCompat src dst 32 id m.typeId) then return none
        return some (← enterMember loc m j ms.length)
    return none

def targetField (src dst : Graph) (ptr root : Nat) (spec : FieldSpec) :
    Result (Option Location) := do
  let mut loc ← startField dst ptr root spec.rootIndex
  for step in spec.steps do
    let found ← match step with
      | .index i => subscript dst ptr loc i
      | .field n t => findMember src dst n t 64 loc
    let some next := found | return none
    loc := next
  return some loc

/-- The size used for direct access is the innermost array element size.
The resize category still belongs to the unwrapped field itself. -/
def elementSize (g : Graph) (ptr : Nat) : Nat → TypeId → Result Nat
  | 0, _ => .error .tooDeep
  | fuel + 1, id => do
    let i ← strip g id
    match (← node g i).kind with
    | .array e .. => elementSize g ptr fuel e
    | _ => objectSize g ptr i

end Silmaril.Machine.BPF.Core
