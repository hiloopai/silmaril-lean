module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BinaryPowers.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Dependencies.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.DependencyGrid

open GuardBinding.Semantics.Decision (wireName)
open ExactRf.Semantics (evalWith)

inductive Kind where
  | addr | data | ctrl
  deriving BEq

def Kind.name : Kind → String
  | .addr => "addr_dep!149"
  | .data => "data_dep!148"
  | .ctrl => "ctrl_dep!147"

def Kind.edges (q : Preexec.DependencyCandidates) : Kind → Preexec.Edges
  | .addr => q.addr
  | .data => q.data
  | .ctrl => q.ctrl

def kinds : List Kind := [.addr, .data, .ctrl]
def carrier : List Nat := (List.range Branch.Rows).reverse

def sourceBit (bs : List Binding) (s : Branch.Shape) (k : Kind) (a b : Nat) : Option Bool := do
  let ids := idMap bs
  let x ← ids.lookup a
  let y ← ids.lookup b
  return (k.edges (Dependencies.projected s)).contains (x,y)

/-- Use the rooted source endpoints even when a guard disables one of them.
No projected model observations or final assertion bits enter this algebra. -/
def supplement (bs : List Binding) (s : Branch.Shape) : Algebra := fun op name sort args => do
  let [.event a,.event b] := args | none
  if op != "uninterpreted" || sort != .bool || !carrier.contains a || !carrier.contains b then none else
    let k ← kinds.find? (fun k => wireName k.name == name)
    return .bool (← sourceBit bs s k a b)

def apply (a : Algebra) (bs : List Binding) (s : Branch.Shape) : Algebra := merge a (supplement bs s)

structure Cell where
  kind : Kind
  fromAid : Nat
  toAid : Nat
  positive : Bool

def Cell.tree (c : Cell) : ExactRf.Tree :=
  let e := fun i => ExactRf.ctor ExactRf.event (PointerSupport.eventName i)
  let relation := ExactRf.ua .bool c.kind.name [e c.fromAid,e c.toAid]
  let literal := toString c.positive
  ExactRf.eq relation (ExactRf.b literal literal [])

/-- The pinned constructor emits projected positive edges first, then the
ordered complement, including diagonals and inactive endpoints. -/
def cells (d : Dependencies.Capture) : List Cell := kinds.flatMap fun k =>
  let yes := k.edges d.projected
  let no := (carrier.flatMap fun a => carrier.map fun b => (a,b)).filter (!yes.contains ·)
  yes.map (fun (a,b) => ⟨k,a,b,true⟩) ++ no.map (fun (a,b) => ⟨k,a,b,false⟩)

def complete (d : Dependencies.Capture) : Bool :=
  let grid := kinds.flatMap fun k => carrier.flatMap fun a => carrier.map fun b => (k,a,b)
  ((cells d).map (fun c => (c.kind,c.fromAid,c.toAid))).isPerm grid

def attached (en : Enumerator.Capture) (it : Enumerator.Iteration) (i : Nat)
    (c : Cell) (r : Enumerator.Referent) : Bool :=
  en.slots[178+i]? == some ⟨178+i,"memory",2+i,r.identity⟩ &&
  it.beforeBlock[178+i]? == some r.identity && ExactRf.matchesTree en.ast 8 r.term c.tree

def check (a : Algebra) (bs : List Binding) (s : Branch.Shape) (d : Dependencies.Capture)
    (en : Enumerator.Capture) (it : Enumerator.Iteration) : Bool :=
  Enumerator.check en && en.ast.functionKey == 484 && d.functionKey == 484 &&
  en.memory.start == 176 && en.memory.queuePrefix == 2 && en.iterations[0]? == some it && it.ordinal == 0 &&
  en.dependencies.length == 108 && (cells d).length == 108 && complete d &&
  ((cells d).zip en.dependencies).zipIdx.all fun ((c,r),i) =>
    sourceBit bs s c.kind c.fromAid c.toAid == some c.positive && attached en it i c r &&
    evalWith a en.ast 56 r.term == some (.bool true)

def ordinals : List Nat := List.range' 178 108

def indexed (src : Inputs) (p : CommonWindow.Prior) (it : Enumerator.Iteration) : Bool :=
  let all := BindSupport.combinedOrdinals src p ++ BinaryPowers.ordinals ++ ordinals
  all.length == 1176 && all == all.eraseDups && all.all (· < it.beforeBlock.length) &&
  it.beforeBlock.length == 1315

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

structure Holds (a : Algebra) (k : Skeleton.Certificate tc o first u es) (d : Dependencies.Capture)
    (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture) (it : Enumerator.Iteration) : Prop where
  previous : BinaryPowers.Holds a src p en it
  projected : Dependencies.Renames k.bindings d.projected (Dependencies.projected k.shape)
  inventory : indexed src p it = true
  count : en.dependencies.length = 108 ∧ (cells d).length = 108
  coverage : complete d = true
  grid : ∀ ri ∈ ((cells d).zip en.dependencies).zipIdx,
    let ((c,r),i) := ri
    sourceBit k.bindings k.shape c.kind c.fromAid c.toAid = some c.positive ∧
    attached en it i c r = true ∧ evalWith a en.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.DependencyGrid
