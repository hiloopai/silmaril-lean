module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.DependencyGrid.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.TargetImpl

open GuardBinding.Semantics.Decision (wireName)
open ExactRf.Semantics (Value evalWith)
open MemoryAssertions (AstSort Node)

structure IntegerType where
  spelling : String
  bytes : Nat
  signed : Bool

def baseTypes : List (String × Nat) :=
  [("ichar_ibty",1),("short_ibty",2),("int_ibty",4),("long_ibty",8),("long_long_ibty",8),("intptr_t_ibty",8)]

def qualified (signed : Bool) : List IntegerType := baseTypes.map fun (name,n) =>
  let q := if signed then "signed_ity" else "unsigned_ity"
  ⟨s!"({q} {name})", n, signed⟩

def types : List IntegerType := qualified true ++ qualified false ++
  [⟨"char_ity",1,true⟩,⟨"bool_ity",1,false⟩,⟨"size_t_ity",8,false⟩,⟨"ptrdiff_t_ity",8,true⟩]

/-- Cerberus's pinned BMC producer uses two's complement and precision
`8 * sizeof` for these types. In particular, its bool maximum is 255;
this is not a specification of the C `_Bool` value range. -/
def minimum (t : IntegerType) : Int := if t.signed then -(2 ^ (8*t.bytes-1)) else 0

def maximum (t : IntegerType) : Int := (2 : Int) ^ (8*t.bytes - if t.signed then 1 else 0) - 1

structure Coordinate where
  name : String
  sort : AstSort
  value : Value

def batch (op : String) (first : Nat) (ts : List IntegerType)
    (sort : AstSort) (value : IntegerType → Value) : List Coordinate :=
  ts.zipIdx.map fun (t,i) =>
    ⟨s!"{op}(\"(basic_ty (integer_bty {t.spelling}))\")!{first+i}", sort, value t⟩

/-- Producer order and keys of the pinned target maps. Native capture
checks the left-hand AST identities against the actual maps. -/
def coordinates : List Coordinate :=
  batch "ivmin" 6 types .int (.int ∘ minimum) ++
  batch "ivmax" 22 types .int (.int ∘ maximum) ++
  batch "sizeof" 38 types .int (fun t => .int t.bytes) ++
  batch "is_unsigned" 54 (types.take 12) .bool (fun t => .bool !t.signed)

def supplement : Algebra := fun op name sort args => do
  if op != "uninterpreted" || !args.isEmpty then none else
    let c ← coordinates.find? (fun c => name == wireName c.name && sort == c.sort)
    return c.value

/-- The scalar algebra supplies default values even for unused nullary
integer and Boolean declarations. Mask only target coordinates at which a
specified value disagrees with that old default; prior root and return
truth under this restricted base is checked below. -/
def restrict (a : Algebra) : Algebra := fun op name sort args =>
  let old := a op name sort args
  match supplement op name sort args with
  | some v => if old == some v then old else none
  | none => old

def apply (a : Algebra) : Algebra := merge (restrict a) supplement

/-- Replay every earlier root in its original typed table under the
restricted base. In particular, no false or undefined root is accepted. -/
def replays (a : Algebra) (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture) : Bool :=
  CommonWindow.replays a p &&
  (CommonWindow.roots src).all (fun r => evalWith a r.ast 56 r.term == some (.bool true)) &&
  (BindSupport.producers src).all (fun r => (atSlot p.scalar r.ordinal).any fun q =>
    evalWith a p.scalar.ast 56 q.term == some (.bool true)) &&
  en.binary.all (fun r => evalWith a en.ast 56 r.term == some (.bool true)) &&
  en.dependencies.all (fun r => evalWith a en.ast 56 r.term == some (.bool true))

/-- Check the whole typed equation, including the exact declaration, nullary
application, and canonical numeral or Boolean literal. -/
def shape (ast : MemoryAssertions.Capture) (c : Coordinate) (root : Nat) : Bool := (do
  let (eq,[lhs,rhs]) ← ast.app root | none
  let (constant,[]) ← ast.app lhs | none
  let literal := match c.value with
    | .int i => ast.terms[rhs]? == some (Node.int i)
    | .bool b => ExactRf.matchesTree ast 2 rhs (ExactRf.b (toString b) (toString b) [])
    | _ => false
  return eq.op == "eq" && eq.name == wireName "=" && eq.parameters.isEmpty &&
    ast.sorts[eq.range]? == some AstSort.bool && eq.domain.map (ast.sorts[·]?) == [some c.sort,some c.sort] &&
    constant.op == "uninterpreted" && constant.name == wireName c.name && constant.domain.isEmpty &&
    constant.parameters.isEmpty && ast.sorts[constant.range]? == some c.sort && literal).getD false

def attached (en : Enumerator.Capture) (it : Enumerator.Iteration) (i : Nat)
    (c : Coordinate) (r : Enumerator.Referent) : Bool :=
  en.slots[i]? == some ⟨i,"impl",i,r.identity⟩ && it.beforeBlock[i]? == some r.identity &&
    shape en.ast c r.term

def sharedSlots : List Nat := [2,18]
def ordinals := List.range 60

/-- The prefix receipt and Enumerator have separate term indices. Match the
entire prefix tree at each overlap; the Enumerator referent is attached to
its batch/slot and pre-block identity by the occurrence and receipt checks. -/
def overlap (p : CommonWindow.Prior) (en : Enumerator.Capture) (it : Enumerator.Iteration) : Bool :=
  sharedSlots.all fun i => (p.ret.slots.find? (·.absolute == i)).any fun old =>
    old.role == "impl" && old.localIndex == i && (en.implementation[i]?).any fun r =>
      en.slots[i]? == some ⟨i,"impl",i,r.identity⟩ && it.beforeBlock[i]? == some r.identity &&
      Projected.Wire.termsSame p.ret.ast en.ast 56 old.installed r.term

def indexed (src : Inputs) (p : CommonWindow.Prior) (it : Enumerator.Iteration) : Bool :=
  let old := BindSupport.combinedOrdinals src p ++ BinaryPowers.ordinals ++ DependencyGrid.ordinals
  let all := old ++ ordinals.filter (!old.contains ·)
  ordinals.filter old.contains == sharedSlots && all.length == 1234 && all == all.eraseDups &&
    all.all (· < it.beforeBlock.length) && it.beforeBlock.length == 1315

def check (a : Algebra) (p : CommonWindow.Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) : Bool :=
  Enumerator.check en && en.ast.functionKey == 484 && en.iterations[0]? == some it && it.ordinal == 0 &&
  en.implementation.length == 60 && coordinates.length == 60 && overlap p en it &&
  (coordinates.zip en.implementation).zipIdx.all fun ((c,r),i) =>
    attached en it i c r && evalWith a en.ast 56 r.term == some (.bool true)

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

structure Holds (a : Algebra) (k : Skeleton.Certificate tc o first u es) (d : Dependencies.Capture)
    (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture) (it : Enumerator.Iteration) : Prop where
  previous : DependencyGrid.Holds a k d src p en it
  inventory : indexed src p it = true
  count : en.implementation.length = 60 ∧ coordinates.length = 60
  shared : overlap p en it = true
  implementation : ∀ ri ∈ (coordinates.zip en.implementation).zipIdx,
    let ((c,r),i) := ri
    attached en it i c r = true ∧ evalWith a en.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.TargetImpl
