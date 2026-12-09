module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.TargetImpl.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonRest

open GuardBinding.Semantics.Decision (wireName)
open ExactRf.Semantics (Value evalWith)
open MemoryAssertions (Node)

/-- Look up the event through the rooted emission/site binding, not a
projected readout. The rooted `expected` recognizer accepts only NA loads,
NA stores, and create; native create is a Memop whose order is NA. -/
def rooted (bs : List Binding) (i : Nat) : Option Binding := bs.find? (·.1.aid == i)

def order (bs : List Binding) (i : Nat) : Option ConcreteRC11.Order :=
  (rooted bs i).map fun b => match b.2.identity.origin with
    | .load | .store | .create => .na

def carrier : List Nat := List.range Branch.Rows

/-- Check the full rooted carrier and raw PO endpoints for the C NA fragment.
Under this predicate the partial interpretation sets `crit` to false and
`check` verifies all 36 original typed `crit` equations in it. Correspondence
with native `compute_crit` is separate and is not proved here. -/
def noRcu (u : Skeleton.Upstream) (bs : List Binding) : Bool :=
  (bs.map (·.1.aid)).isPerm carrier && carrier.all (fun i => order bs i == some .na) &&
  u.po.all (fun (i,j) => order bs i == some .na && order bs j == some .na)

def supplement (u : Skeleton.Upstream) (bs : List Binding) : Algebra := fun op name sort args =>
  match args with
  | [] => if op == "constructor" && name == wireName "NA" && sort == Projected.memOrder
    then some (.memOrder .na) else none
  | [.event i] =>
    if op != "uninterpreted" then none else
    if name == wireName "aid!164" && sort == .int then (rooted bs i).map fun b => .int b.1.aid
    else if name == wireName "memord!160" && sort == Projected.memOrder then Value.memOrder <$> order bs i
    else none
  | [.event i,.event j] =>
    if op == "uninterpreted" && name == wireName "crit!146" && sort == .bool &&
      carrier.contains i && carrier.contains j && noRcu u bs then some (.bool false) else none
  | _ => none

def apply (a : Algebra) (u : Skeleton.Upstream) (bs : List Binding) : Algebra := merge a (supplement u bs)

inductive Cell where
  | aid (i : Nat)
  | order (i : Nat)
  | crit (i j : Nat)

def cells : List Cell := carrier.map .aid ++ carrier.map .order ++
  (carrier.reverse.flatMap fun i => carrier.reverse.map (.crit i))

def ordinals : List Nat := List.range' 382 6 ++ List.range' 418 6 ++ List.range' 466 36

def eventTerm (i : Nat) : ExactRf.Tree := ExactRf.ctor ExactRf.event (PointerSupport.eventName i)

def shape (u : Skeleton.Upstream) (bs : List Binding) (ast : MemoryAssertions.Capture)
    (c : Cell) (root : Nat) : Bool := (do
  let tree ← match c with
    | .aid i => do
      let b ← rooted bs i
      let (_, [_, rhs]) ← ast.app root | none
      if ast.terms[rhs]? == some (Node.int b.1.aid) then
        some (ExactRf.eq (ExactRf.ua .int "aid!164" [eventTerm i]) (.ref .int rhs)) else none
    | .order i =>
      if order bs i == some ConcreteRC11.Order.na then some (ExactRf.eq
        (ExactRf.ua Projected.memOrder "memord!160" [eventTerm i]) (ExactRf.ctor Projected.memOrder "NA")) else none
    | .crit i j =>
      if noRcu u bs then some (ExactRf.eq (ExactRf.ua .bool "crit!146" [eventTerm i,eventTerm j])
        (ExactRf.b "false" "false" [])) else none
  return ExactRf.matchesTree ast 8 root tree).getD false

def attached (u : Skeleton.Upstream) (bs : List Binding) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (i : Nat) (c : Cell) (r : Enumerator.Referent) : Bool :=
  (ordinals[i]?).any fun n => en.slots[n]? == some ⟨n,"memory",n-176,r.identity⟩ &&
    it.beforeBlock[n]? == some r.identity && shape u bs en.ast c r.term

def check (a : Algebra) (u : Skeleton.Upstream) (bs : List Binding) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) : Bool :=
  Enumerator.check en && en.ast.functionKey == 484 && u.functionKey == 484 && en.memory.start == 176 &&
  en.memory.queuePrefix == 2 && en.iterations[0]? == some it && it.ordinal == 0 && noRcu u bs &&
  en.commonRest.length == 48 && cells.length == 48 &&
  (cells.zip en.commonRest).zipIdx.all fun ((c,r),i) =>
    attached u bs en it i c r && evalWith a en.ast 56 r.term == some (.bool true)

def indexed (src : Inputs) (p : CommonWindow.Prior) (it : Enumerator.Iteration) : Bool :=
  let old := BindSupport.combinedOrdinals src p ++ BinaryPowers.ordinals ++ DependencyGrid.ordinals
  let old := old ++ TargetImpl.ordinals.filter (!old.contains ·)
  let all := old ++ ordinals
  all.length == 1282 && all == all.eraseDups && all.all (· < it.beforeBlock.length) && it.beforeBlock.length == 1315

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

structure Holds (a : Algebra) (k : Skeleton.Certificate tc o first u es) (d : Dependencies.Capture)
    (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture) (it : Enumerator.Iteration) : Prop where
  previous : TargetImpl.Holds a k d src p en it
  inventory : indexed src p it = true
  source : noRcu u k.bindings = true
  count : en.commonRest.length = 48 ∧ cells.length = 48
  added : ∀ ri ∈ (cells.zip en.commonRest).zipIdx,
    let ((c,r),i) := ri
    attached u k.bindings en it i c r = true ∧ evalWith a en.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonRest
