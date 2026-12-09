module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindTail.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.PnviSeven

open GuardBinding.Semantics.Decision (wireName)
open PointerSupport (Pattern ua ctor index eq symbolicBase addr)
open ExactRf.Semantics (evalWith)
open OrdinaryVerdicts.Reverse.JointWindow (Root)

def multiplierName := "align_multiplier: 1!186"

def baseIndex (a : Algebra) : Option Int := do
  let .address z ← a "uninterpreted" (wireName PointerSupport.baseName) addr [] | none
  return z

/-- The multiplier is an existential arithmetic choice, not allocation
metadata or a readout. Its nullary Int coordinate may have a scalar default. -/
def witness (base : Int) (m : Enumerator.Pnvi) : Int := base / m.alignment

def supplement (base : Int) (m : Enumerator.Pnvi) : Algebra := fun op nm s xs =>
  if op != "uninterpreted" then none else
  match xs with
  | [] => if nm == wireName multiplierName && s == .int then some (.int (witness base m)) else none
  | [.int n] =>
    if n != m.allocation then none
    else if nm == wireName "__alloc_min!1" && s == .int then some (.int base)
    else if nm == wireName "__alloc_max!2" && s == .int then some (.int (base + m.size))
    else if nm == wireName "is_dynamic_alloc!5" && s == .bool then some (.bool false)
    else none
  | [.address n] => if n == base && nm == wireName "is_atomic!3" && s == .bool then some (.bool false) else none
  | _ => none

def apply (a : Algebra) (base : Int) (m : Enumerator.Pnvi) : Algebra :=
  merge (fun op nm s xs => if op == "uninterpreted" && nm == wireName multiplierName &&
    s == .int && xs.isEmpty then none else a op nm s xs) (supplement base m)

def formulas (m : Enumerator.Pnvi) : List Pattern :=
  let n := Pattern.numeral ∘ Int.ofNat
  let add := fun x y => Pattern.app "add" "+" .int [] [x,y]
  let b := index symbolicBase
  let last := add (n m.size) b
  let f := Pattern.app "false" "false" .bool [] []
  let mul := ua multiplierName .int
  [eq (ua "__alloc_max!2" .int [n m.allocation]) last,
   eq (ua "__alloc_min!1" .int [n m.allocation]) b,
   eq (ua "is_atomic!3" .bool [ctor "addr_pnvi" addr [add b (n 0)]]) f,
   eq (ua "is_dynamic_alloc!5" .bool [n m.allocation]) f,
   eq b (Pattern.app "mul" "*" .int [] [n m.alignment,mul]),
   Pattern.app "gt" ">" .bool [] [mul,n 0],
   Pattern.app "lt" "<" .bool [] [add b (n m.size),n m.limit]]

def boundSlots : List Nat := [170,171]
def ordinals := BindTail.excluded

def checkMetadata (bs : List Binding) (p : CommonWindow.Prior) (en : Enumerator.Capture)
    (m : Enumerator.Pnvi) : Bool :=
  m.allocation == 1 && m.size == 4 && m.alignment == 4 && m.limit == 2147483648 &&
  (CommonRest.rooted bs 0).any (fun b => b.2.identity.origin == .create && b.2.identity.root == .initializer) &&
  PointerSupport.matchTree en.ast 12 m.base.term symbolicBase &&
  (atSlot p.scalar 172).any (fun q => (PointerSupport.producer 1 true).any fun f =>
    PointerSupport.matchTree p.scalar.ast 12 q.term f)

def attached (p : CommonWindow.Prior) (en : Enumerator.Capture) (it : Enumerator.Iteration)
    (i : Nat) (r : Enumerator.Referent) (f : Pattern) : Bool :=
  let bind := boundSlots.contains i
  en.slots[i]? == some ⟨i, if bind then "bind-let" else "memory", i - (if bind then 93 else 176),r.identity⟩ &&
  it.beforeBlock[i]? == some r.identity && PointerSupport.matchTree en.ast 16 r.term f &&
  (!bind || (atSlot p.scalar i).any (fun q => q.role == "bind-let" && q.within == i-93 &&
    SameTerm p.scalar en.ast q.term r.term))

def check (a : Algebra) (bs : List Binding) (p : CommonWindow.Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (base : Int) (m : Enumerator.Pnvi) : Bool :=
  Enumerator.check en && en.ast.functionKey == 484 && en.iterations[0]? == some it && it.ordinal == 0 &&
  (en.pnvi.map (fun n => (n.allocation,n.size,n.alignment,n.limit,n.base,n.roots))) ==
    some (m.allocation,m.size,m.alignment,m.limit,m.base,m.roots) &&
  checkMetadata bs p en m && baseIndex a == some base && 0 < witness base m &&
  base == m.alignment * witness base m && base + m.size < m.limit && m.roots.length == 7 &&
  ((ordinals.zip m.roots).zip (formulas m)).all fun ((i,r),f) =>
    attached p en it i r f && evalWith (apply a base m) en.ast 56 r.term == some (.bool true)

def rows (ast : MemoryAssertions.Capture) (ordinals : List Nat) (rs : List Enumerator.Referent) : List Root :=
  (ordinals.zip rs).map fun (i,r) => ⟨i,ast,r.term⟩

/-- The prior receipt-local roots, choosing the previously certified prefix
representative at overlaps 2, 18, and 99. -/
def before (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture) : List Root :=
  p.roots ++ (CommonWindow.roots src).map (fun r => ⟨r.ordinal,r.ast,r.term⟩) ++
  ((BindSupport.producers src).filter (·.ordinal != 99)).filterMap (fun r =>
    (atSlot p.scalar r.ordinal).map fun q => ⟨q.index,p.scalar.ast,q.term⟩) ++
  rows en.ast BinaryPowers.ordinals en.binary ++ rows en.ast DependencyGrid.ordinals en.dependencies ++
  (rows en.ast TargetImpl.ordinals en.implementation).filter (fun r => !TargetImpl.sharedSlots.contains r.ordinal) ++
  rows en.ast CommonRest.ordinals en.commonRest ++ rows en.ast BindTail.ordinals en.bindTail

def indexed (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture) (it : Enumerator.Iteration) : Bool :=
  let all := (before src p en).map Root.ordinal ++ ordinals
  it.beforeBlock.length == 1315 && all.isPerm (List.range 1315)

def replays (a : Algebra) (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture) : Bool :=
  (before src p en).all (fun r => evalWith a r.ast 56 r.term == some (.bool true)) &&
  evalWith a p.ret.ast 56 p.ret.original == some (.loadedInt (.specified 23))

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

structure Holds (a : Algebra) (k : Skeleton.Certificate tc o first u es) (d : Dependencies.Capture)
    (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture) (it : Enumerator.Iteration)
    (base : Int) (m : Enumerator.Pnvi) : Prop where
  identity : BindTail.Holds a k d src p en it
  inventory : indexed src p en it = true
  previous : ∀ r ∈ before src p en, evalWith (apply a base m) r.ast 56 r.term = some (.bool true)
  returned : evalWith (apply a base m) p.ret.ast 56 p.ret.original = some (.loadedInt (.specified 23))
  metadata : checkMetadata k.bindings p en m = true
  count : m.roots.length = 7
  added : ∀ rf ∈ (ordinals.zip m.roots).zip (formulas m),
    let ((i,r),f) := rf
    attached p en it i r f = true ∧ evalWith (apply a base m) en.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.PnviSeven
