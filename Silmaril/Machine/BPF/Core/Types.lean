module

public import Silmaril.Machine.BPF.BTF.Graph
public import Silmaril.Machine.BPF.Core.Values

/-! # Root candidates, field compatibility and structural type matching -/

@[expose] public section
namespace Silmaril.Machine.BPF.Core
open BTF

def requireSome {α : Type} (e : Error) : Option α → Result α
  | none => .error e
  | some a => .ok a

def nameAt (g : Graph) (off : StrOff) : Result Symbol :=
  requireSome .badString (g.stringAt off)

def node (g : Graph) (id : TypeId) : Result Node :=
  requireSome .badType (g.lookup id)

def strip (g : Graph) (id : TypeId) : Result TypeId :=
  requireSome .badType (g.resolve id)

def objectSize (g : Graph) (ptrBytes id : Nat) : Result Nat := do
  let n ← requireSome .unsized (g.sizeOf ptrBytes id)
  if n > 0xffffffff then throw .tooLarge
  return n

/-- The two enum kinds form one class for root discovery. -/
def rootClass : Kind → Nat
  | .int .. => 1 | .ptr .. => 2 | .array .. => 3
  | .struct_ .. => 4 | .union_ .. => 5 | .enum_ .. | .enum64 .. => 6
  | .fwd .. => 7 | .typedef .. => 8 | .volatile .. => 9
  | .const .. => 10 | .restrict .. => 11 | .func .. => 12
  | .funcProto .. => 13 | .var .. => 14 | .dataSec .. => 15
  | .float .. => 16 | .declTag .. => 17 | .typeTag .. => 18

def candidates (src dst : Graph) (id : TypeId) : Result (List TypeId) := do
  let t ← node src id
  let name ← nameAt src t.nameOff
  if name.isEmpty then throw .anonymousRoot
  let key := essential name
  let found ← dst.types.zipIdx.filterM fun (u, _) => do
    if rootClass t.kind != rootClass u.kind then return false
    return key == essential (← nameAt dst u.nameOff)
  return found.map (fun p => p.2 + 1)

def members? : Kind → Option (List Member)
  | .struct_ _ _ ms | .union_ _ _ ms => some ms
  | _ => none

def variants? : Kind → Option (List Enumerator)
  | .enum_ _ _ es | .enum64 _ _ es => some es
  | _ => none

def isSigned : Kind → Bool
  | .int _ enc .. => enc % 2 == 1
  | .enum_ _ s _ | .enum64 _ s _ => s
  | _ => false

/-- Direct memory size adjustment uses the full encoding comparison in libbpf. -/
def resizeKind : Kind → Resize
  | .ptr _ => .pointer
  | .int _ enc .. => if enc == 1 then .other else .unsignedInt
  | _ => .other

def sameName (src dst : Graph) (i j : StrOff) : Result Bool := do
  return essential (← nameAt src i) == essential (← nameAt dst j)

/-- Field access tolerates changed aggregate kind, integer width and array length. -/
def fieldsCompat (src dst : Graph) : Nat → TypeId → TypeId → Result Bool
  | 0, _, _ => .error .tooDeep
  | fuel + 1, i, j => do
    let a ← node src (← strip src i)
    let b ← node dst (← strip dst j)
    if (members? a.kind).isSome && (members? b.kind).isSome then return true
    if rootClass a.kind != rootClass b.kind then return false
    match a.kind, b.kind with
    | .ptr _, _ | .float _, _ => return true
    | .int _ _ x _, .int _ _ y _ => return x == 0 && y == 0
    | .array x .., .array y .. => fieldsCompat src dst fuel x y
    | .enum_ .., _ | .enum64 .., _ | .fwd .., _ =>
      let x ← nameAt src a.nameOff
      let y ← nameAt dst b.nameOff
      return x.isEmpty || y.isEmpty || essential x == essential y
    | _, _ => return false

/-- Forwards and definitions can correspond behind pointers in TYPE_MATCHES. -/
def aggregateClass : Kind → Option Bool
  | .struct_ .. => some false
  | .union_ .. => some true
  | .fwd u => some u
  | _ => none

/-- Root discovery precedes this comparison. Strict matching is directional.
Fuel bounds the combined depth of array, pointer, member and signature edges. -/
def compareTypes (src dst : Graph) (strict : Bool) :
    Nat → Bool → TypeId → TypeId → Result Bool
  | 0, _, _, _ => .error .tooDeep
  | fuel + 1, behind, i, j => do
    let x ← strip src i
    let y ← strip dst j
    if x == 0 || y == 0 then return x == y
    let a ← node src x
    let b ← node dst y
    if strict then
      if !(← sameName src dst a.nameOff b.nameOff) then return false
      if behind && (aggregateClass a.kind).isSome then
        return aggregateClass a.kind == aggregateClass b.kind
    if rootClass a.kind != rootClass b.kind then return false
    let recur := compareTypes src dst strict fuel
    match a.kind, b.kind with
    | .fwd u, .fwd v => return !strict || u == v
    | .int s _ off _, .int t _ off' _ =>
      if strict then return s == t && isSigned a.kind == isSigned b.kind
      return off == 0 && off' == 0
    | .ptr p, .ptr q => recur true p q
    | .array p _ n, .array q _ m =>
      if strict && n != m then return false
      recur behind p q
    | .struct_ _ _ ms, .struct_ _ _ ns | .union_ _ _ ms, .union_ _ _ ns =>
      if !strict then return true
      if ms.length > ns.length then return false
      ms.allM fun m => ns.anyM fun n => do
        if !(← sameName src dst m.nameOff n.nameOff) then return false
        recur behind m.typeId n.typeId
    | .enum_ s _ es, .enum_ t _ fs | .enum64 s _ es, .enum64 t _ fs
    | .enum_ s _ es, .enum64 t _ fs | .enum64 s _ es, .enum_ t _ fs =>
      if !strict then return true
      if s != t || es.length > fs.length then return false
      es.allM fun e => fs.anyM fun f => sameName src dst e.nameOff f.nameOff
    | .funcProto r ps, .funcProto r' qs =>
      if ps.length != qs.length then return false
      let args ← (ps.zip qs).allM fun (p, q) => recur behind p.typeId q.typeId
      if !args then return false
      recur behind r r'
    | _, _ => return false

end Silmaril.Machine.BPF.Core
