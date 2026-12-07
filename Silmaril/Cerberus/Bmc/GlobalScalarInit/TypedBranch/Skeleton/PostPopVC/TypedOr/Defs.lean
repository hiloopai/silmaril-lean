module

public import Silmaril.Logic.Smt.SExpr.Defs
public import Init.Data.List.Perm

/-! # Standalone typed structural transport for the pinned later VC query

The decoder checks the typed wire and expands local references to complete
structural terms. Comparison preserves every assertion position and the
tracking literal. Only the nine observed immediate Boolean disjunctions
may permute their siblings. The wire is not an SMT-LIB script. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr

open Silmaril.Logic.Smt

inductive Row where
  | fixed (term : SE)
  | disj (siblings : List SE)

structure Packet where
  datatypes : List SE
  assertions : List Row
  tracker : SE

/-- In a shared interpretation, identical complete sorted terms have the
same value. The only surrounding operator we reinterpret here is `or`. -/
def Row.eval (v : SE → Bool) : Row → Bool
  | .fixed t => v t
  | .disj ts => ts.any v

def Packet.eval (v : SE → Bool) (p : Packet) : Bool :=
  p.assertions.all (Row.eval v) && v p.tracker

def rowCheck : Row → Row → Bool
  | .fixed a, .fixed b => decide (a = b)
  | .disj xs, .disj ys => decide (xs.Perm ys ∧ xs ≠ ys)
  | _, _ => false

def changed : List Nat := [94, 96, 103, 109, 141, 143, 147, 151, 153]

def check (a b : Packet) : Bool :=
  decide (a.datatypes = b.datatypes) && decide (a.tracker = b.tracker) &&
  (a.assertions.length == 1316 && b.assertions.length == 1316) &&
  (a.assertions.zip b.assertions).all (fun (x,y) => rowCheck x y)

def boolSort : SE := .atom "bool"
def intSort : SE := .atom "int"

def symbol (s : String) : Bool :=
  match s.toList with
  | 'x' :: cs => !cs.isEmpty && cs.length % 2 == 0 &&
      cs.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))
  | _ => false

def nat : SE → Option Nat
  | .atom s => do
      guard (s.length ≤ 7)
      let n ← s.toNat?
      guard (toString n == s)
      return n
  | _ => none

def sortCheck (names : List String) : SE → Bool
  | .atom s => s == "bool" || s == "int"
  | .list [.atom "dt", .atom name] => names.contains name
  | .list [.atom "array", a, b] => sortCheck names a && sortCheck names b
  | _ => false

def dtName : SE → Option String
  | .list (.atom s :: _ :: _) => if symbol s then some s else none
  | _ => none

def fieldType (names : List String) : SE → Option SE
  | .list [.atom s, ty] => if symbol s && sortCheck names ty then some ty else none
  | _ => none

def constructor (names : List String) : SE → Option (List SE)
  | .list (.atom s :: fields) => if symbol s then fields.mapM (fieldType names) else none
  | _ => none

def datatype (names : List String) : SE → Option (String × List (List SE))
  | t@(.list (_ :: ctors)) => return (← dtName t, ← ctors.mapM (constructor names))
  | _ => none

abbrev Signature := List (String × List (List SE))

def roleProfile (sig : Signature) (role name : String) (ord : SE) (field : List SE) :
    Option (List SE × SE) := do
  let dt := SE.list [.atom "dt", .atom name]
  let cs ← sig.lookup name
  let fields ← cs[← nat ord]?
  match role, field with
  | "ctor", [] => return (fields, dt)
  | "is", [] => return ([dt], boolSort)
  | "access", [f] => return ([dt], ← fields[← nat f]?)
  | _, _ => none

def builtin (op : String) (domain : List SE) (range : SE) (args : List SE) : Bool :=
  let b := boolSort
  let i := intSort
  if op == "and" || op == "or" then
    decide (domain = [b,b] ∧ range = b ∧ 2 ≤ args.length) && args.all (fun t => decide (t = b))
  else if ["add", "sub", "mul"].contains op then
    decide (domain = [i,i] ∧ range = i ∧ 2 ≤ args.length) && args.all (fun t => decide (t = i))
  else if domain = args then
    match op, domain with
    | "true", [] | "false", [] => decide (range = b)
    | "not", [x] => decide (x = b ∧ range = b)
    | "implies", [x,y] => decide (x = b ∧ y = b ∧ range = b)
    | "ge", [x,y] | "gt", [x,y] | "le", [x,y] | "lt", [x,y] =>
        decide (x = i ∧ y = i ∧ range = b)
    | "mod", [x,y] => decide (x = i ∧ y = i ∧ range = i)
    | "eq", [x,y] => decide (x = y ∧ range = b)
    | "ite", [c,x,y] => decide (c = b ∧ x = range ∧ y = range)
    | "select", [.list [.atom "array", k, v], key] => decide (k = key ∧ v = range)
    | _, _ => false
  else false

def profileCheck (sig : Signature) (ty : SE) (args : List SE) : SE → Bool
  | .list [.atom "uf", .atom name, .list domain, range] =>
      symbol name && decide (args = domain ∧ ty = range)
  | .list [.atom "op", .atom op, .list domain, range] =>
      decide (ty = range) && builtin op domain range args
  | .list (.atom role :: .atom name :: ord :: fields) =>
      decide (roleProfile sig role name ord fields = some (args,ty))
  | _ => false

structure Node where
  ty : SE
  key : SE
  kids : List Nat
  weight : Nat
  expanded : SE

/-- The previous-node table contains only fully typed entries; all child
references are backwards. The expanded equality key includes the result
sort, declaration/profile and the full ordered child trees. -/
def node (sig : Signature) (earlier : Array Node) : SE → Option Node
  | .list [ix, ty, term] => do
      guard ((← nat ix) == earlier.size && sortCheck (sig.map Prod.fst) ty)
      let (key, refs, children) ← match term with
        | .list [.atom "int-lit", .atom n] => do
            guard (decide (ty = intSort) && n.length ≤ 512)
            let k ← n.toInt?
            guard (toString k == n)
            pure (term, [], [])
        | .list [.atom "app", key, .list raw] => do
            let refs ← raw.mapM nat
            let ns ← refs.mapM fun k => earlier[k]?
            guard (profileCheck sig ty (ns.map Node.ty) key)
            pure (key, refs, ns)
        | _ => none
      let weight := children.foldl (fun n child => n + child.weight) 1
      guard (weight ≤ 4096)
      return ⟨ty, key, refs, weight, .list [ty, key, .list (children.map Node.expanded)]⟩
  | _ => none

def orKey : SE := .list [.atom "op", .atom "or", .list [boolSort,boolSort], boolSort]
def impliesKey : SE := .list [.atom "op", .atom "implies", .list [boolSort,boolSort], boolSort]

def row (i : Nat) (n : Node) : Option Row := do
  guard (decide (n.ty = boolSort))
  if changed.contains i then
    let .list [_, _, .list cs] := n.expanded | none
    guard (decide (n.key = orKey))
    return .disj cs
  else return .fixed n.expanded

def reachable (ns : Array Node) (roots : List Nat) : Bool := Id.run do
  let mut marked := roots.foldl (fun a i => a.set! i true) (Array.replicate ns.size false)
  for j in [:ns.size] do
    let i := ns.size - 1 - j
    if marked[i]! then
      if let some n := ns[i]? then
        for k in n.kids do
          marked := marked.set! k true
  return marked.all id

/-- Restrict the packet lexer before calling the common S-expression parser.
In particular, the prototype's wire does not accept comments or quoted names. -/
def wireBytes (bytes : ByteArray) : Bool := Id.run do
  let mut depth : Nat := 0
  for b in bytes do
    let n := b.toNat
    if n == 40 then
      depth := depth + 1
      if depth > 32 then return false
    else if n == 41 then
      if depth == 0 then return false
      depth := depth - 1
    else if !(n == 32 || n == 10 || n == 9 || n == 45 ||
        (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122)) then
      return false
  return depth == 0

/-- The validated packet and its original packet-local root and node references.
These references are meaningful only within this one decoded typed DAG. -/
structure LinkedPacket where
  packet : Packet
  nodes : Array Node
  roots : List Nat
  tracker : Nat

def decodeLinkedForm (enabled : Bool) (form : SE) : Option LinkedPacket := do
  let .list [.atom "typed-or-dag-v1", .list [.atom "pin", .atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"],
    .list [.atom "proof-mode", .atom mode], .list (.atom "datatypes" :: dts),
    .list (.atom "nodes" :: ts), .list (.atom "assertions" :: roots), .list [.atom "tracker", tr]] := form
    | none
  guard (mode == (if enabled then "1" else "0") && roots.length == 1316)
  let names ← dts.mapM dtName
  guard (names == names.mergeSort && names.Nodup)
  let sig ← dts.mapM (datatype names)
  let ns ← ts.foldlM (fun a t => return a.push (← node sig a t)) #[]
  let roots ← roots.mapM nat
  let tracker ← nat tr
  let input ← roots.mapM fun k => ns[k]?
  let t ← ns[tracker]?
  let .list [.atom "uf", _, .list [], .atom "bool"] := t.key | none
  let last ← input.getLast?
  guard (decide (t.ty = boolSort ∧ last.key = impliesKey) && last.kids.head? == some tracker)
  guard (reachable ns (tracker :: roots))
  let assertions ← input.zipIdx |>.mapM fun (n,i) => row i n
  return ⟨⟨dts, assertions, t.expanded⟩, ns, roots, tracker⟩

def decodeForm (enabled : Bool) (form : SE) : Option Packet :=
  (decodeLinkedForm enabled form).map LinkedPacket.packet

def decodeLinked (enabled : Bool) (bytes : ByteArray) : Option LinkedPacket := do
  guard (bytes.size ≤ 2_000_000 && wireBytes bytes)
  let some [form] := readForms bytes.data.toList | none
  decodeLinkedForm enabled form

def decode (enabled : Bool) (bytes : ByteArray) : Option Packet :=
  (decodeLinked enabled bytes).map LinkedPacket.packet

def validate (disabled enabled : ByteArray) : Bool :=
  match decode false disabled, decode true enabled with
  | some a, some b => check a b
  | _, _ => false

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
