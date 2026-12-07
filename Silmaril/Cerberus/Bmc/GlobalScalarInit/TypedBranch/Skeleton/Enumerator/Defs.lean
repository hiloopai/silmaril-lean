module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Defs

/-! A bounded receipt for the original solver queue and a pre-block model of
its real enumerator. The replay observer checks Z3 object identity and truth;
this checker validates the receipt's local identities, typed return syntax,
relative and absolute slots, and blocking history, not a portable Z3 model. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator

open Silmaril.Logic.Smt GuardBinding
open GuardBinding.Semantics.Decision (wireName)
open MemoryAssertions (AstSort)

structure Referent where
  identity : Nat
  term : Nat
  deriving BEq

structure Slot where
  ordinal : Nat
  role : String
  within : Nat
  root : Nat
  deriving BEq

structure Tracked where
  payload : Referent
  tracker : Referent
  installed : Referent
  deriving BEq

structure CatSlot where
  key : String
  fromAid : Nat
  toAid : Nat
  generic : Nat
  withinMemory : Nat
  ordinal : Nat
  root : Nat
  deriving BEq

structure MemorySlice where
  start : Nat
  queuePrefix : Nat
  common : Nat
  generic : Nat
  count : Nat
  cat : List CatSlot

structure ReturnSource where
  expression : Referent
  constructed : List Referent
  simplified : List Referent

structure Iteration where
  ordinal : Nat
  beforeBlock : List Nat
  assertionsChecked : Nat
  payloadsChecked : Nat
  readoutsCompared : Nat
  neededCompletion : Nat
  source : Referent
  evaluated : Referent
  extracted : Referent
  signedResult : Int
  blockInput : Referent
  blocker : Referent
  deriving BEq

inductive Status where
  | unsat | unknown
  deriving BEq

structure Pnvi where
  allocation : Nat
  size : Nat
  alignment : Nat
  limit : Nat
  base : Referent
  roots : List Referent

structure Capture where
  slots : List Slot
  inputs : List (String × List Nat)
  tracked : List Tracked
  memory : MemorySlice
  ret : ReturnSource
  iterations : List Iteration
  terminal : Status
  ast : MemoryAssertions.Capture
  binary : List Referent := []
  dependencies : List Referent := []
  implementation : List Referent := []
  commonRest : List Referent := []
  bindTail : List Referent := []
  pnvi : Option Pnvi := none

def referentOf : SE → Option Referent
  | .list [i,t] => do return ⟨← natural i,← natural t⟩
  | _ => none

def slotOf : SE → Option Slot
  | .list [i,.atom role,j,r] => do return ⟨← natural i,role,← natural j,← natural r⟩
  | _ => none

def inputOf : SE → Option (String × List Nat)
  | .list [.atom role,.list ids] => do return (role,← ids.mapM natural)
  | _ => none

def trackedOf : SE → Option Tracked
  | .list [p,t,a] => do return ⟨← referentOf p,← referentOf t,← referentOf a⟩
  | _ => none

def catSlotOf : SE → Option CatSlot
  | .list [.atom k,a,b,g,m,i,r] => do
    return ⟨k,← natural a,← natural b,← natural g,← natural m,← natural i,← natural r⟩
  | _ => none

def iterOf : SE → Option Iteration
  | .list [i,.list qs,.list [.atom "revalidated",a,p,d,c],
      .list [.atom "return",s,v,e,.list [.atom "specified-int",.atom z]],.list [.atom "block",b,n]] => do
    return ⟨← natural i,← qs.mapM natural,← natural a,← natural p,← natural d,← natural c,
      ← referentOf s,← referentOf v,← referentOf e,← z.toInt?,← referentOf b,← referentOf n⟩
  | _ => none

def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 128*1024 then none else
    let [.list forms] ← readForms input.toUTF8.data.toList | none
    let [.atom "enumerator-v1",
      .list [.atom "stage", .atom "original-installation-and-enumerator-before-block"],
      .list [.atom "pin", .atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"],
      .list [.atom "function-key", fn], .list [.atom "slots", .list slots],
      .list [.atom "inputs", .list inputs], .list [.atom "tracked", .list tracked],
      .list [.atom "memory", start,pfx,common,generic,count,.list linked],
      .list [.atom "return", expr, .list raw, .list installed],
      .list [.atom "iterations", .list its], .list [.atom "terminal", .atom terminal],
      .list [.atom "sorts", .list ss], .list [.atom "decls", .list ds], .list [.atom "terms", .list ts]] :=
      forms.take 14 | none
    let status ← if terminal == "unsat-status" then some Status.unsat
      else if terminal == "unknown-status" then some Status.unknown else none
    let a ← MemoryAssertions.decodePayload fn [pfx,common,generic,count] [] [] ss ds ts
    let mem : MemorySlice := ⟨← natural start,a.queuePrefix,a.commonCount,a.genericCount,a.queueCount,
      ← linked.mapM catSlotOf⟩
    let ret : ReturnSource := ⟨← referentOf expr,← raw.mapM referentOf,← installed.mapM referentOf⟩
    let extra := forms.drop 14
    let (pnviForm, extra) := match extra.reverse with
      | .list (.atom "pnvi-typed" :: ps) :: rest => (some ps, rest.reverse)
      | _ => (none, extra)
    let pnvi ← match pnviForm with
      | none => some none
      | some [id,sz,align,limit,base,.list xs] =>
          some <$> (do return (⟨← natural id,← natural sz,← natural align,← natural limit,
            ← referentOf base,← xs.mapM referentOf⟩ : Pnvi))
      | _ => none
    let (tail, extra) := match extra.reverse with
      | .list [.atom "bind-tail-typed", .list xs] :: rest => (xs, rest.reverse)
      | _ => ([], extra)
    let (common, extra) := match extra.reverse with
      | .list [.atom "common-rest-typed", .list cs] :: rest => (cs, rest.reverse)
      | _ => ([], extra)
    let (binary, deps, impl) ← match extra with
      | [] => some ([],[],[])
      | [.list [.atom "binary-typed", .list rs]] => some (rs,[],[])
      | [.list [.atom "binary-typed", .list rs], .list [.atom "dependencies-typed", .list ds]] =>
          some (rs,ds,[])
      | [.list [.atom "binary-typed", .list rs], .list [.atom "dependencies-typed", .list ds],
          .list [.atom "impl-typed", .atom "clang9_x86_64-apple-darwin16.7.0", .list is]] => some (rs,ds,is)
      | _ => none
    return ⟨← slots.mapM slotOf,← inputs.mapM inputOf,← tracked.mapM trackedOf,mem,ret,
      ← its.mapM iterOf,status,a,← binary.mapM referentOf,← deps.mapM referentOf,← impl.mapM referentOf,
      ← common.mapM referentOf,← tail.mapM referentOf,pnvi⟩

def roles : List String := ["initial","impl","binary","bind-let","return","memory","tracked"]
def Capture.ids (c : Capture) := c.slots.map Slot.root

def termSort (a : MemoryAssertions.Capture) (i : Nat) : Option AstSort := do
  if let some (.int _) := a.terms[i]? then return .int
  let (d,_) ← a.app i
  a.sorts[d.range]?

def appIs (a : MemoryAssertions.Capture) (ref : Referent) (op name : String)
    (sort : AstSort) (args : List Referent) : Bool :=
  (a.app ref.term).any fun (d,xs) => d.op == op && d.name == wireName name && d.parameters.isEmpty &&
    a.sorts[d.range]? == some sort && xs == args.map Referent.term &&
    d.domain.map (fun i => a.sorts[i]?) == args.map (fun r => termSort a r.term)

def isBool (a : MemoryAssertions.Capture) (r : Referent) := termSort a r.term == some .bool

def trackingOk (a : MemoryAssertions.Capture) (t : Tracked) : Bool :=
  isBool a t.payload &&
    (a.app t.tracker.term).any (fun (d,xs) => d.op == "uninterpreted" && xs.isEmpty &&
      d.domain.isEmpty && a.sorts[d.range]? == some .bool) &&
    (t.installed == t.payload || appIs a t.installed "implies" "=>" .bool [t.tracker,t.payload])

def loadedIntSort := ExactRf.vint

def typedResult (a : MemoryAssertions.Capture) (r : Referent) (z : Int) : Bool :=
  ((a.app r.term).bind fun (d,xs) => do
    let [argument] := xs | none
    return (d.op == "constructor" && d.name == wireName "specified_Int" &&
      d.parameters == [ExactRf.sym "specified_Int"] && a.sorts[d.range]? == some loadedIntSort && d.domain.map (fun i => a.sorts[i]?) == [some .int] &&
      a.terms[argument]? == some (.int z))).getD false

def Capture.typedRefs (c : Capture) : List Referent :=
  [c.ret.expression] ++ c.ret.constructed ++ c.ret.simplified ++
  c.tracked.flatMap (fun t => [t.payload,t.tracker,t.installed]) ++
  c.iterations.flatMap (fun it => [it.source,it.evaluated,it.extracted,it.blockInput,it.blocker]) ++ c.binary ++ c.dependencies ++ c.implementation ++ c.commonRest ++ c.bindTail ++
  (c.pnvi.map (fun p => p.base :: p.roots)).getD []

def referencesOk (c : Capture) : Bool :=
  let refs := c.typedRefs.eraseDups
  let ids := refs.map Referent.identity
  let ts := refs.map Referent.term
  ids == ids.eraseDups && ts == ts.eraseDups && ids.all (· < 8192) &&
    ts.all (· < c.ast.terms.size) && c.ids.all (· < 8192)

def slotCheck (c : Capture) : Bool :=
  let observed := c.inputs.flatMap fun (role,rs) =>
    let xs := if role == "tracked" then c.tracked.map (·.installed.identity) else rs
    xs.zipIdx |>.map (fun (r,i) => (role,i,r))
  c.inputs.map Prod.fst == roles &&
    c.inputs.lookup "tracked" == some (c.tracked.map (·.payload.identity)) && c.tracked.all (trackingOk c.ast) &&
    c.slots == (observed.zipIdx.map fun ((role,j,r),i) => (⟨i,role,j,r⟩ : Slot)) &&
    c.slots.length < 4096 && c.slots.length > 0

def slotCatOk (c : Capture) (x : CatSlot) : Bool :=
  let m := c.memory
  x.generic < m.generic && x.withinMemory == m.queuePrefix + x.generic && x.withinMemory < m.count &&
    x.ordinal == m.start + x.withinMemory &&
    c.slots[x.ordinal]? == some ⟨x.ordinal,"memory",x.withinMemory,x.root⟩

def memoryCheck (c : Capture) : Bool :=
  let m := c.memory
  let slots := c.slots.filter (·.role == "memory")
  let gs := m.cat.map CatSlot.generic
  !m.cat.isEmpty && gs == gs.eraseDups && m.common ≤ m.generic && m.queuePrefix + m.generic ≤ m.count &&
  m.count == slots.length && (slots.head?).any (fun x => x.ordinal == m.start) && m.cat.all (slotCatOk c)

def retCheck (c : Capture) : Bool :=
  termSort c.ast c.ret.expression.term == some loadedIntSort &&
  c.ret.constructed.length == c.ret.simplified.length &&
  (c.ret.constructed ++ c.ret.simplified).all (isBool c.ast) &&
  c.inputs.lookup "return" == some (c.ret.simplified.map Referent.identity)

def iterCheck (c : Capture) (n : Nat) (queue : List Nat) (it : Iteration) : Bool :=
  it.ordinal == n && it.beforeBlock == queue && it.assertionsChecked == queue.length &&
  it.payloadsChecked == c.tracked.length && it.neededCompletion ≤ it.assertionsChecked + it.payloadsChecked &&
  it.readoutsCompared > 0 && it.source == c.ret.expression && it.evaluated == it.extracted &&
  typedResult c.ast it.evaluated it.signedResult && isBool c.ast it.blockInput &&
  !queue.contains it.blocker.identity && appIs c.ast it.blocker "not" "not" .bool [it.blockInput]

def historyCheck (c : Capture) : Nat → List Nat → List Iteration → Bool
  | _,_,[] => true
  | n,q,it::rest => iterCheck c n q it && historyCheck c (n+1) (q ++ [it.blocker.identity]) rest

/-- Remaining non-allocator BindLet slots in the pinned original queue.
Keep every occurrence, including repeated AST identities for literal true. -/
def bindTailSlots : List Nat :=
  [101,102,103,104,105,106,107,112,114,116,117,118,119,120,121,122,127,129,131,133,144,154,160,161,166,168].map (· - 93)

def check (c : Capture) : Bool :=
  MemoryAssertions.tablesOk c.ast && referencesOk c && slotCheck c && memoryCheck c && retCheck c &&
  (c.binary.isEmpty || (c.inputs.lookup "binary" == some (c.binary.map Referent.identity) &&
    c.binary.all (isBool c.ast))) &&
  (c.dependencies.isEmpty || ((c.inputs.lookup "memory").any fun ids =>
    ((ids.drop c.memory.queuePrefix).take 108) == c.dependencies.map Referent.identity &&
    c.dependencies.all (isBool c.ast))) &&
  (c.implementation.isEmpty || (c.inputs.lookup "impl" == some (c.implementation.map Referent.identity) &&
    c.implementation.all (isBool c.ast))) &&
  (c.commonRest.isEmpty || ((c.inputs.lookup "memory").any fun ids =>
    let generic := ids.drop c.memory.queuePrefix
    (((generic.drop 204).take 6) ++ ((generic.drop 240).take 6) ++ ((generic.drop 288).take 36)) ==
      c.commonRest.map Referent.identity && c.commonRest.all (isBool c.ast))) &&
  (c.bindTail.isEmpty || ((c.inputs.lookup "bind-let").any fun ids =>
    bindTailSlots.mapM (fun i => ids[i]?) == some (c.bindTail.map Referent.identity) &&
    c.bindTail.all (isBool c.ast))) &&
  !c.iterations.isEmpty && c.iterations.length ≤ 32 && historyCheck c 0 c.ids c.iterations

/-- The old structural CAT receipt uses memory-local slots. The new receipt
records the same installed roots by absolute solver slot as well, with the
observer checking AST identity in the running solver. -/
def agreesCat (c : Capture) (cat : CatSource.Capture) : Bool :=
  let a := cat.rf.ast
  let actual := c.memory.cat.map (fun x => (x.key,x.fromAid,x.toAid,x.generic,x.withinMemory))
  let expected := cat.entries.filterMap fun x => x.slots.map (fun (g,q) => (x.key,x.fromAid,x.toAid,g,q))
  a.functionKey == c.ast.functionKey && c.memory.queuePrefix == a.queuePrefix && c.memory.common == a.commonCount &&
  c.memory.generic == a.genericCount && c.memory.count == a.queueCount && actual.isPerm expected

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator
