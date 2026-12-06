module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected

open Silmaril.Logic.Smt GuardBinding GuardBinding.Semantics.Decision
open MemoryAssertions (AstSort)
open ExactRf (Tree ua ctor eq andT event eventType loaded ptr addr vint base)

/- Structural correspondence across independently indexed capture tables.
Actual expression identity is checked in the observer, in one Z3 context. -/
namespace Wire

abbrev Ast := MemoryAssertions.Capture

def sortsSame (a b : Ast) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,i,j =>
    match a.sorts[i]?, b.sorts[j]? with
    | some (.array da ra), some (.array db rb) => sortsSame a b n da db && sortsSame a b n ra rb
    | some s,some t => s == t
    | _,_ => false

def declsSame (a b : Ast) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,i,j => ((do
    let x ← a.decls[i]?
    let y ← b.decls[j]?
    let cross := fun p q => match p,q with
      | SE.list [.atom "decl",u],.list [.atom "decl",v] =>
        ((do return declsSame a b n (← natural u) (← natural v)) : Option Bool).getD false
      | .list [.atom "sort",u],.list [.atom "sort",v] =>
        ((do return sortsSame a b n (← natural u) (← natural v)) : Option Bool).getD false
      | p,q => p == q
    return x.op == y.op && x.name == y.name && sortsSame a b n x.range y.range &&
      x.domain.length == y.domain.length && (x.domain.zip y.domain).all (fun (u,v) => sortsSame a b n u v) &&
      x.parameters.length == y.parameters.length && (x.parameters.zip y.parameters).all (fun (u,v) => cross u v)) :
      Option Bool).getD false

def termsSame (a b : Ast) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,i,j => match a.terms[i]?, b.terms[j]? with
    | some (.int x), some (.int y) => x == y
    | some (.app da xs), some (.app db ys) =>
      declsSame a b 32 da db && xs.length == ys.length &&
        (xs.zip ys).all (fun (x,y) => termsSame a b n x y)
    | _,_ => false

end Wire

abbrev matchesAst (e : Execution) := ExactRf.matchesTree e.ast 40

def Source.eventRef (s : Source) : Tree := .ref ExactRf.event s.event

def truth (e : Execution) (i : Nat) : Option Bool :=
  if matchesAst e i (CatSource.bool true) then some true
  else if matchesAst e i (CatSource.bool false) then some false else none

def integerValue (e : Execution) (i : Nat) : Option Int := do
  let .int n ← e.ast.terms[i]? | none
  return n

def addressValue (e : Execution) (i : Nat) : Option Int := do
  let (_, [arg]) ← e.ast.app i | none
  if matchesAst e i (ctor addr "addr_pnvi" [.ref .int arg]) then integerValue e arg else none

def activeIds (e : Execution) := e.sources.filterMap (fun s =>
  if truth e s.guardValue == some true then some s.aid else none)

def ordinaryIds (e : Execution) := (activeIds e).filter (fun i =>
  (e.source i).any (fun s => s.tid != e.initialTid))

def restrict (ids : List Nat) (xs : List Edge) : List Edge :=
  xs.filter (fun (a,b) => ids.contains a && ids.contains b)

def project (e : Execution) (xs : List Edge) : List Edge := restrict (ordinaryIds e) xs

def sourceCheck (e : Execution) (s : Source) : Bool :=
  matchesAst e s.event (CatSource.ev s.aid) && matchesAst e s.guardTerm (ExactRf.guard s.eventRef) &&
  (truth e s.guardValue).isSome && Enumerator.termSort e.ast s.rawGuard == some .bool &&
  Enumerator.termSort e.ast s.pointer == some ptr && Enumerator.termSort e.ast s.primitive == some vint &&
  ((s.tid == e.initialTid) == (s.aid == 0))

def memOrder := PointerSupport.datatype "MemordType"
def readTags := ["aid","tid","type","order","base","max","payload","primitive","co-clock"]

def fieldOk (e : Execution) (s : Source) (tag : String) (field : Readout) : Bool :=
  let application sort name := matchesAst e field.term (ua sort name [s.eventRef])
  let sort k := Enumerator.termSort e.ast field.value == some k
  match tag with
  | "aid" => application .int "aid!164" && integerValue e field.value == some (Int.ofNat s.aid)
  | "tid" => application .int "tid!163" && integerValue e field.value == some s.tid
  | "type" => application eventType "etype!161" &&
    matchesAst e field.value (ctor eventType (if s.read then "Load" else "Store"))
  | "order" => application memOrder "memord!160" && matchesAst e field.value (ctor memOrder "NA")
  | "base" => application addr "addr!159" && (addressValue e field.value).isSome
  | "max" => application addr "addr_max!158" && (addressValue e field.value).isSome
  | "payload" => application loaded (if s.read then "rval!157" else "wval!156") &&
    (e.readout s.aid "primitive").any (fun p => matchesAst e field.value
      (ctor loaded "loaded_ty_base" [ctor base "base_loaded_int" [.ref vint p.value]]))
  | "primitive" => field.term == s.primitive && sort vint
  | "co-clock" => application .int "co_clk!153" && (integerValue e field.value).isSome
  | "rf-inv" => s.read && application event "rf_inv!155" && e.sources.any (·.event == field.value)
  | _ => false

def readRowCheck (e : Execution) (aid : Nat) (rs : List (String × Readout)) : Bool :=
  (e.source aid).any fun s =>
    (rs.map Prod.fst).isPerm (readTags ++ if s.read then ["rf-inv"] else []) &&
    rs.all (fun (tag,r) => fieldOk e s tag r)

def actionCheck (e : Execution) (act : Action) : Bool :=
  (e.source act.aid).any (fun s => s.tid == act.tid && s.read == act.read) &&
    (e.readout act.aid "base").any (·.value == act.base) &&
    (e.readout act.aid "payload").any (·.value == act.payload)

def viewCheck (e : Execution) : Bool :=
  (e.reads.map Prod.fst).isPerm (activeIds e) && e.reads.all (fun (i,rs) => readRowCheck e i rs) &&
  (e.active.map Action.aid).isPerm (activeIds e) && e.active.all (actionCheck e) &&
  (e.projected.map Action.aid).isPerm (ordinaryIds e) && e.projected.all (actionCheck e) && e.sc.isEmpty &&
  e.threads.isPerm ((e.projected.map Action.tid).eraseDups)

def relationKeys : List (String × String) :=
  [("core","po"),("core","asw"),("core","rf"),("core","co"),
   ("extra","same_loc"),("extra","addr"),("extra","data"),("extra","ctrl"),
   ("derived","addr"),("derived","data"),("ub","race")].map (fun (r,n) => (r,wireName n))

def cellTree (r : Relation) (a b : Source) : Option Tree :=
  let binary name := ua .bool name [a.eventRef,b.eventRef]
  if r.name == wireName "po" then some (binary "po!152") else
  if r.name == wireName "asw" then some (binary "asw!151") else
  if r.name == wireName "same_loc" then some (binary "same_loc!154") else
  if r.name == wireName "addr" then some (binary "addr_dep!149") else
  if r.name == wireName "data" then some (binary "data_dep!148") else
  if r.name == wireName "ctrl" then some (binary "ctrl_dep!147") else
  if r.name == wireName "race" then some (binary "race!165") else
  if r.name == wireName "rf" then some (CatSource.rfMap a.aid b.aid) else
  if r.name == wireName "co" then some (CatSource.coMap a.aid b.aid) else none

def cellCheck (e : Execution) (r : Relation) (c : Cell) : Bool :=
  ((do
    let a ← e.source c.source
    let b ← e.source c.target
    let tree ← cellTree r a b
    return matchesAst e c.term tree) : Option Bool).getD false

def relationCheck (e : Execution) (r : Relation) : Bool :=
  let ids := activeIds e
  (r.cells.map Cell.ends).isPerm (ids.flatMap fun i => ids.map fun j => (i,j)) &&
  r.cells.all (cellCheck e r) &&
  (if r.role == "core" then r.upstreamActive.any (List.isPerm r.edges) else r.upstreamActive.isNone) &&
  (if r.role == "extra" then r.returned.isNone else r.returned.any (List.isPerm (project e r.edges)))

def edges (e : Execution) (role name : String) : List Edge :=
  (e.relation role (wireName name)).map Relation.edges |>.getD []

def derivedCheck (e : Execution) : Bool :=
  ["addr","data"].all (fun n =>
    let a := (e.relation "extra" (wireName n)).map Relation.cells
    let b := (e.relation "derived" (wireName n)).map Relation.cells
    (a.bind (fun xs => b.map (fun ys => xs.isPerm ys))).getD false) &&
  e.raceFree == (project e (edges e "ub" "race")).isEmpty

/-- PNVI read/read equality, directional read/write inclusion, and write/write
inclusion in either direction, using the captured inclusive event maxima. -/
def locationBits (e : Execution) : Bool :=
  let get i k := (e.readout i k).bind (fun r => addressValue e r.value)
  (e.relation "extra" (wireName "same_loc")).any fun r => r.cells.all fun c =>
    ((do
      let a ← e.source c.source
      let b ← e.source c.target
      let x ← get a.aid "base"
      let y ← get b.aid "base"
      let xmax ← get a.aid "max"
      let ymax ← get b.aid "max"
      let ab := decide (y ≤ x ∧ x ≤ ymax)
      let ba := decide (x ≤ y ∧ y ≤ xmax)
      return c.bit == if a.read then (if b.read then x == y else ab) else (if b.read then ba else ab || ba)) :
      Option Bool).getD false

/-- Check the builtin `rf` and `co` bits against their retained operands on
all ordered active pairs, not only the positive witness endpoints. -/
def operandBits (e : Execution) : Bool :=
  let clock i := (e.readout i "co-clock").bind (fun v => integerValue e v.value)
  ["rf","co"].all fun k => (e.relation "core" (wireName k)).any fun r => r.cells.all fun c =>
    ((do
      let a ← e.source c.source
      let b ← e.source c.target
      if k == "rf" then
        if b.read then return c.bit == ((← e.readout b.aid "rf-inv").value == a.event)
        else return !c.bit
      else
        let x ← clock a.aid
        let y ← clock b.aid
        return c.bit == (!a.read && !b.read && decide (x < y) && (edges e "extra" "same_loc").contains c.ends)) :
      Option Bool).getD false

def literalTree (e : Execution) (l : Literal) : Option Tree := do
  let s ← e.source l.source
  if l.role == "guard" then
    return eq (.ref .bool s.guardTerm) (.ref .bool s.guardValue)
  else
    let r ← e.relation "core" (wireName l.role)
    let c ← r.cells.find? (·.ends == (l.source,l.target))
    return eq (.ref .bool c.term) (CatSource.bool true)

def blockCheck (e : Execution) : Bool :=
  let keys := (activeIds e).map (fun i => ("guard",i,i)) ++
    ["rf","co"].flatMap (fun k => (edges e "core" k).map fun (a,b) => (k,a,b))
  (e.literals.map Literal.key).isPerm keys &&
  e.literals.all (fun l => (literalTree e l).any (matchesAst e l.term)) &&
  (e.ast.app e.block).any (fun (d,xs) => d.op == "and" && d.name == wireName "and" && d.parameters.isEmpty &&
    e.ast.sorts[d.range]? == some .bool && d.domain.map (fun i => e.ast.sorts[i]?) == [some .bool,some .bool] &&
    xs.isPerm (e.literals.map Literal.term))

def checkExecution (e : Execution) : Bool :=
  let uf := (e.ast.decls.filter (·.op == "uninterpreted")).toList.map (·.name)
  MemoryAssertions.tablesOk e.ast && uf == uf.eraseDups && e.initialTid == -1 &&
  (e.sources.map Source.aid).isPerm (List.range 6) && e.sources.all (sourceCheck e) &&
  (activeIds e).contains 0 && viewCheck e && (e.relations.map Relation.keys).isPerm relationKeys &&
  e.relations.all (relationCheck e) && derivedCheck e && locationBits e && operandBits e && blockCheck e

def agreesSource (e : Execution) (cat : CatSource.Capture) : Bool :=
  let a := cat.rf.ast
  e.ast.functionKey == a.functionKey && (e.sources.map Source.aid).isPerm (a.rows.map MemoryAssertions.Row.aid) &&
  e.sources.all fun s => (a.rows.find? (·.aid == s.aid)).any fun r =>
    s.tid == r.tid && s.read == r.read &&
    [(s.event,r.event),(s.rawGuard,r.guard),(s.pointer,r.pointer),(s.primitive,r.value)].all
      (fun (i,j) => Wire.termsSame e.ast a 64 i j)

def agreesIteration (e : Execution) (r : Enumerator.Capture) (it : Enumerator.Iteration) : Bool :=
  e.iteration == it.ordinal && e.ast.functionKey == r.ast.functionKey &&
  [(e.retExpr,it.source.term),(e.retValue,it.extracted.term),(e.block,it.blockInput.term)].all
    (fun (a,b) => Wire.termsSame e.ast r.ast 64 a b)

def agreesDependencies (e : Execution) (d : Dependencies.Capture) : Bool :=
  e.ast.functionKey == d.functionKey &&
  [("addr",d.projected.addr),("data",d.projected.data),("ctrl",d.projected.ctrl)].all fun (k,es) =>
    (edges e "extra" k).isPerm (restrict (activeIds e) es)

def agreesSkeleton (e : Execution) (s : Branch.SkeletonV1.Capture) : Bool :=
  e.ast.functionKey == s.functionKey && e.initialTid == s.initialThread &&
  (e.sources.map Source.aid).isPerm (s.rows.map Branch.SkeletonV1.Row.id) &&
  e.sources.all (fun a => (s.rows.find? (·.id == a.aid)).any fun r =>
    a.tid == r.thread && decide (r.kind = (if a.read then .load else .store))) &&
  (edges e "core" "po").isPerm (restrict (activeIds e) s.po) &&
  (edges e "core" "asw").isPerm (restrict (activeIds e) s.asw)

/-- Equality of observed terms in one receipt. This is not yet a theorem
that the installed return-binding slice forces the primitive result. -/
def observedReturn (e : Execution) : Bool := (e.readout 5 "primitive").any (·.value == e.retValue)

def check (p : Capture) (r : Enumerator.Capture) (cat : CatSource.Capture) (d : Dependencies.Capture)
    (s : Branch.SkeletonV1.Capture) : Bool :=
  p.functionKey == r.ast.functionKey && !p.executions.isEmpty && p.executions.length == r.iterations.length &&
  (p.executions.zip r.iterations).all (fun (e,it) =>
    checkExecution e && agreesSource e cat && agreesIteration e r it && agreesDependencies e d &&
    agreesSkeleton e s && observedReturn e)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
