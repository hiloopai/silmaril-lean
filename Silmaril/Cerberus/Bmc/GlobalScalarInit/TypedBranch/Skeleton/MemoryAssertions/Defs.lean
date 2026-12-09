module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Dependencies.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.MemoryAssertions

open Silmaril.Logic.Smt GuardBinding
open GuardBinding.Semantics.Decision (wireName)

inductive AstSort where
  | bool | int | datatype (name : String) | array (domain range : Nat)
  deriving BEq, DecidableEq

structure Declaration where
  op : String
  name : String
  domain : List Nat
  range : Nat
  parameters : List SE
  deriving BEq

inductive Node where
  | int (value : Int)
  | app (declaration : Nat) (args : List Nat)
  deriving BEq

structure Row where
  aid : Nat
  tid : Int
  read : Bool
  event : Nat
  guard : Nat
  pointer : Nat
  value : Nat
  deriving BEq

structure Assertion where
  aid : Nat
  genericSlot : Nat
  queueSlot : Nat
  term : Nat
  deriving BEq

structure Capture where
  functionKey : Nat
  queuePrefix : Nat
  commonCount : Nat
  genericCount : Nat
  queueCount : Nat
  rows : List Row
  groups : List (String × List Assertion)
  sorts : Array AstSort
  decls : Array Declaration
  terms : Array Node
  deriving BEq

private def integer : SE → Option Int
  | .atom s => s.toInt?
  | _ => none

private def name (s : String) : Bool := (hex s).isSome

private def sort : SE → Option AstSort
  | .atom "bool" => some .bool
  | .atom "int" => some .int
  | .list [.atom "datatype", .atom s] => if name s then some (.datatype s) else none
  | .list [.atom "array", a, b] => do return .array (← natural a) (← natural b)
  | _ => none

private def ops : List String := ["true", "false", "eq", "and", "or", "not", "implies", "ite",
  "add", "sub", "mul", "le", "lt", "ge", "gt", "mod", "neg", "select", "store", "const-array",
  "constructor", "is", "accessor", "uninterpreted"]

private def decl : SE → Option Declaration
  | .list [.atom op, .atom sym, .list domain, range, .list params] => do
    if ops.contains op && name sym then
      return ⟨op, sym, ← domain.mapM natural, ← natural range, params⟩
    else none
  | _ => none

private def node : SE → Option Node
  | .list [.atom "int", z] => return .int (← integer z)
  | .list (.atom "app" :: d :: args) => return .app (← natural d) (← args.mapM natural)
  | _ => none

private def row : SE → Option Row
  | .list [id, t, .atom k, e, g, p, v] => do
    if k == "read" || k == "write" then
      return ⟨← natural id, ← integer t, k == "read", ← natural e, ← natural g, ← natural p, ← natural v⟩
    else none
  | _ => none

private def assertion : SE → Option Assertion
  | .list [id, g, q, t] => return ⟨← natural id, ← natural g, ← natural q, ← natural t⟩
  | _ => none

private def group : SE → Option (String × List Assertion)
  | .list [.atom k, .list as] => return (k, ← as.mapM assertion)
  | _ => none

private def table {α : Type} (decodeEntry : SE → Option α) (xs : List SE) : Option (Array α) :=
  xs.foldlM (fun acc x => do
    let .list [i,v] := x | none
    if (← natural i) == acc.size && acc.size < 4096 then return acc.push (← decodeEntry v) else none) #[]

/-- Shared contents decoder for independently tagged memory sidecars. -/
def decodePayload (fn : SE) (queue rs gs ss ds ts : List SE) : Option Capture := do
  let [p,c,g,q] := queue | none
  return ⟨← natural fn, ← natural p, ← natural c, ← natural g, ← natural q,
    ← rs.mapM row, ← gs.mapM group, ← table sort ss, ← table decl ds, ← table node ts⟩

/-- Decode the bounded local-identity tables. A separate check validates their
references, assertion slots and correspondence to the typed carrier. -/
def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 128 * 1024 then none else
    let some [.list [.atom "memory-assertions-v1",
      .list [.atom "stage", .atom "generic-cat-after-construction-before-solver-add"],
      .list [.atom "pin", .atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"],
      .list [.atom "function-key", fn], .list (.atom "queue" :: queue),
      .list [.atom "rows", .list rs], .list [.atom "groups", .list gs],
      .list [.atom "sorts", .list ss], .list [.atom "decls", .list ds], .list [.atom "terms", .list ts]]] :=
      readForms input.toUTF8.data.toList | none
    decodePayload fn queue rs gs ss ds ts

/-- Resolve only the captured application and its declaration identity. -/
@[expose] def Capture.app (c : Capture) (i : Nat) : Option (Declaration × List Nat) := do
  let .app d args ← c.terms[i]? | none
  return (← c.decls[d]?, args)

private def termRefsOk (c : Capture) : Bool :=
  let allowed := (List.range 64).foldl (fun (seen : Array Bool) _ => c.terms.map fun t =>
    match t with
    | .int _ => true
    | .app d args => d < c.decls.size && args.all (fun i => seen[i]?.getD false)) #[]
  allowed.all id

def tablesOk (c : Capture) : Bool :=
  let s i := i < c.sorts.size
  c.sorts.all (fun x => match x with
    | .array a b => c.sorts[a]? == some .int && (match c.sorts[b]? with | some (.datatype _) => true | _ => false)
    | _ => true) &&
  c.decls.all (fun d => ops.contains d.op && name d.name && d.domain.all s && s d.range && d.parameters.all (fun p => match p with
    | .list [.atom "decl", i] => (natural i).any (· < c.decls.size)
    | .list [.atom "sort", i] => (natural i).any s
    | .list [.atom "int", i] => (integer i).isSome
    | .list [.atom "symbol", .atom sym] => name sym
    | _ => false)) &&
  termRefsOk c

private def guardMatches (c : Capture) : Nat → Nat → SE → Bool
  | 0, _, _ => false
  | n+1, i, e => ((do
    let (d,args) ← c.app i
    match d.op, args, e with
    | "true", [], .atom a | "false", [], .atom a => return a == d.op
    | "uninterpreted", [], .list [.atom "const", .atom sym, ty] =>
      return sym == d.name && (some ty == match c.sorts[d.range]? with
        | some .bool => some (.atom "bool")
        | some (.datatype s) => some (.list [.atom "datatype", .atom s])
        | _ => none)
    | "is", [a], .list [.atom "is", .atom ctorName, arg] => do
      let [.list [.atom "decl", ref]] := d.parameters | none
      let ctor ← c.decls[← natural ref]?
      return ctor.name == ctorName && guardMatches c n a arg
    | "and", _, .list (.atom k :: es) | "or", _, .list (.atom k :: es)
    | "not", [_], .list (.atom k :: es) =>
      return d.op == k && args.length == es.length && (args.zip es).all (fun (a,b) => guardMatches c n a b)
    | _, _, _ => return false) : Option Bool) == some true

private def loadedName (c : Capture) (i : Nat) : Option SE := do
  let (d,[]) ← c.app i | none
  let some (.datatype s) := c.sorts[d.range]? | none
  if d.op == "uninterpreted" && s == wireName "Loaded_Int" then
    some (.list [.atom "const", .atom d.name, .list [.atom "datatype", .atom s]]) else none

private def argsFor (c : Capture) (op : String) (i : Nat) : Option (List Nat) := do
  let (d,args) ← c.app i
  if d.op == op then some args else none

private def namedArgs (c : Capture) (op nm : String) (i : Nat) : Option (List Nat) := do
  let (d,args) ← c.app i
  if d.op == op && d.name == wireName nm then some args else none

private def intConstant (c : Capture) (nm : String) (i : Nat) : Bool :=
  ((do
    let (d,[]) ← c.app i | none
    return d.op == "uninterpreted" && d.name == wireName nm && d.domain.isEmpty &&
      d.parameters.isEmpty && c.sorts[d.range]? == some .int) : Option Bool) == some true

private def payload (c : Capture) (i : Nat) : Option Nat := do
  let [base] ← namedArgs c "constructor" "loaded_ty_base" i | none
  let [value] ← namedArgs c "constructor" "base_loaded_int" base | none
  return value

private def eventType (c : Capture) (ev : Nat) (kind : String) (i : Nat) : Option Bool := do
  let [lhs,rhs] ← argsFor c "eq" i | none
  return namedArgs c "uninterpreted" "etype!161" lhs == some [ev] &&
    namedArgs c "constructor" kind rhs == some []

private def rfCases (c : Capture) (r : Row) (src : Nat) (i : Nat) : Option Bool := do
  let [unspecified, range, equality] ← argsFor c "ite" i | none
  let [_,_] ← argsFor c "or" unspecified | none
  let [_,low,high] ← argsFor c "and" range | none
  let [_,lo] ← argsFor c "ge" low | none
  let [_,hi] ← argsFor c "le" high | none
  let [rval,indexed] ← argsFor c "eq" equality | none
  let [_,base,wrapped] ← argsFor c "ite" indexed | none
  let [selected] ← namedArgs c "constructor" "loaded_ty_base" wrapped | none
  let [_,_] ← argsFor c "select" selected | none
  return namedArgs c "uninterpreted" "rval!157" rval == some [r.event] &&
    namedArgs c "uninterpreted" "wval!156" base == some [src] &&
    intConstant c Semantics.Decision.minName lo && intConstant c Semantics.Decision.maxName hi

private def attaches (c : Capture) (expectedGuard : Nat → SE) (label : String) (r : Row)
    (t : Nat) : Option Bool := do
  if label == "rf" then
    let [act,body] ← argsFor c "implies" t | none
    let [domain,loc,value,srcGuard] ← argsFor c "and" body | none
    let [event,src] ← namedArgs c "uninterpreted" "same_loc!154" loc | none
    let [read] ← namedArgs c "uninterpreted" "rf_inv!155" src | none
    let [store,rmw] ← argsFor c "or" domain | none
    return namedArgs c "uninterpreted" "guard!162" act == some [r.event] &&
      event == r.event && read == r.event &&
      eventType c src "Store" store == some true && eventType c src "RMW" rmw == some true &&
      rfCases c r src value == some true && namedArgs c "uninterpreted" "guard!162" srcGuard == some [src]
  else
    let getter ← [("aid","aid!164"),("type","etype!161"),("guard","guard!162"),("base","addr!159"),
      ("max","addr_max!158"),("rval","rval!157"),("wval","wval!156")].lookup label
    let [lhs,rhs] ← argsFor c "eq" t | none
    if namedArgs c "uninterpreted" getter lhs != some [r.event] then return false
    match label with
    | "aid" => match c.terms[rhs]? with | some (.int z) => return z == r.aid | _ => return false
    | "type" => return namedArgs c "constructor" (if r.read then "Load" else "Store") rhs == some []
    | "guard" => return guardMatches c 64 rhs (expectedGuard r.aid)
    | "base" => return namedArgs c "accessor" "get_addr" rhs == some [r.pointer]
    | "max" =>
      let [sum] ← namedArgs c "constructor" "addr_pnvi" rhs | none
      let [idx,span] ← argsFor c "add" sum | none
      let [base] ← namedArgs c "accessor" "get_index_pnvi" idx | none
      let .int 3 ← c.terms[span]? | none
      return namedArgs c "accessor" "get_addr" base == some [r.pointer]
    | "rval" => return payload c rhs == some r.value
    | "wval" =>
      let p ← payload c rhs
      return r.tid != -1 || (p == r.value && (namedArgs c "constructor" "unspecified_Int" p).isSome)
    | _ => return true

private def manifest (c : Capture) (expectedGuard : Nat → SE) : Bool :=
  let all := c.rows.map Row.aid
  let reads := (c.rows.filter Row.read).map Row.aid
  let writes := (c.rows.filter (! ·.read)).map Row.aid
  let groups := [("aid",all),("type",all),("guard",all),("base",all),("max",all),
    ("rval",reads),("wval",writes),("rf",reads)]
  let slots := c.groups.flatMap (fun (_,as) => as.map Assertion.genericSlot)
  c.commonCount ≤ c.genericCount && c.queuePrefix + c.genericCount ≤ c.queueCount &&
  slots.length == slots.eraseDups.length &&
  c.groups.map (fun (k,as) => (k,as.map Assertion.aid)) == groups &&
  c.groups.all (fun (label,as) => as.all fun a =>
    a.genericSlot < c.commonCount && a.queueSlot == c.queuePrefix + a.genericSlot &&
    ((c.rows.find? (·.aid == a.aid)).bind (fun r => attaches c expectedGuard label r a.term)) == some true)

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}

/-- Link this structural observation to the joint static carrier. No term is
asserted true here, and `guard` RHS simplification is not given semantics. -/
def check {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
    (s : Dependencies.StaticActivity k d g) (c : Capture) : Bool :=
  let evDecls := c.rows.filterMap (fun (r : Row) => match c.terms[r.event]? with
    | some (Node.app declId []) => some declId
    | _ => none)
  let yes := upstreamId k.bindings k.shape.body.yes.id
  let no := upstreamId k.bindings k.shape.body.no.id
  let guard i := if some i == yes then g.positive else if some i == no then g.negative else .atom "true"
  c.functionKey == u.functionKey && (c.rows.map Row.aid).isPerm (u.initial ++ u.ordinary) &&
  evDecls.length == c.rows.length && evDecls.length == evDecls.eraseDups.length &&
  tablesOk c && manifest c guard &&
  c.rows.all (fun r => (do
    let urow ← u.rows.find? (·.id == r.aid)
    let (decl, []) ← c.app r.event | none
    let addr ← c.terms[r.pointer]?
    let _ ← c.terms[r.value]?
    let kind := if r.read then Branch.SkeletonV1.Kind.load else .store
    let event := decl.op == "constructor" && c.sorts[decl.range]? == some (.datatype (wireName "Event"))
    let load := if r.read then
      if r.aid == s.link.guardLoadId then loadedName c r.value == some s.link.guardLoad
      else r.aid == s.link.resultLoadId && loadedName c r.value == some s.link.resultLoad
      else true
    let ptr := match addr with | .app _ _ => true | _ => false
    return event && ptr && load && r.tid == urow.thread && kind == urow.kind &&
      guardMatches c 64 r.guard urow.guard) == some true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.MemoryAssertions
