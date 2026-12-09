module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindSupport.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BinaryPowers

open GuardBinding.Semantics.Decision (wireName)
open ExactRf.Semantics (evalWith)

def name := wireName "__bmc_builtin_bin_exp!0"
def power (i : Nat) : Int := (2 : Int) ^ i

/-- Fill only the 33 bounded coordinates, and never override a defined
application of the existing interpretation. -/
def supplement : Algebra := fun op nm sort args =>
  match args with
  | [.int z] => if op == "uninterpreted" && nm == name && sort == .int && 0 ≤ z && z ≤ 32 then
      some (.int (power z.toNat)) else none
  | _ => none

def apply (prior : Algebra) : Algebra := merge prior supplement

def ordinals : List Nat := List.range' 60 33

/-- Recognize exactly the typed equality with exponent `i` and numeral
`2^i`. Neither the observed truth value nor the slot suffices. -/
def shape (a : MemoryAssertions.Capture) (i root : Nat) : Bool := (do
  let (d,[lhs,rhs]) ← a.app root | none
  let (f,[exponent]) ← a.app lhs | none
  return d.op == "eq" && d.name == wireName "=" && d.parameters.isEmpty &&
    a.sorts[d.range]? == some MemoryAssertions.AstSort.bool &&
    d.domain.map (a.sorts[·]?) == [some MemoryAssertions.AstSort.int, some MemoryAssertions.AstSort.int] &&
    f.op == "uninterpreted" && f.name == name && f.parameters.isEmpty &&
    a.sorts[f.range]? == some MemoryAssertions.AstSort.int &&
    f.domain.map (a.sorts[·]?) == [some MemoryAssertions.AstSort.int] &&
    a.terms[exponent]? == some (MemoryAssertions.Node.int i) &&
    a.terms[rhs]? == some (MemoryAssertions.Node.int (power i))).getD false

def attached (en : Enumerator.Capture) (it : Enumerator.Iteration) (i : Nat)
    (r : Enumerator.Referent) : Bool :=
  en.slots[60 + i]? == some ⟨60 + i, "binary", i, r.identity⟩ &&
    it.beforeBlock[60 + i]? == some r.identity && shape en.ast i r.term

def check (a : Algebra) (en : Enumerator.Capture) (it : Enumerator.Iteration) : Bool :=
  Enumerator.check en && en.ast.functionKey == 484 && en.iterations[0]? == some it && it.ordinal == 0 &&
  en.binary.length == 33 && en.binary.zipIdx.all fun (r,i) =>
    attached en it i r && evalWith a en.ast 56 r.term == some (.bool true)

def indexed (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) : Bool :=
  let all := BindSupport.combinedOrdinals src p ++ ordinals
  all.length == 1068 && all == all.eraseDups && all.all (· < it.beforeBlock.length) &&
  it.beforeBlock.length == 1315 && en.slots.length == 1315

structure Holds (a : Algebra) (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) : Prop where
  previous : BindSupport.Holds a src p en it
  inventory : indexed src p en it = true
  count : en.binary.length = 33
  binary : ∀ ri ∈ en.binary.zipIdx, attached en it ri.2 ri.1 = true ∧
    evalWith a en.ast 56 ri.1.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BinaryPowers
