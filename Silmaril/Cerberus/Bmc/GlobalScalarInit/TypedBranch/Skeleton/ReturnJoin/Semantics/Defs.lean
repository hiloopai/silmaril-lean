module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin

open GuardBinding (TermSort)
open GuardBinding.Semantics.Decision (wireName)
open ExactRf.Semantics (Value evalWith evalTreeWith)

abbrev Valuation := CatSource.Semantics.Valuation

/-- Return-only syntax extends the CAT evaluator; constants, the row-5
primitive, guard, pointer and accessor are read from the same valuation. -/
def apply (v : Valuation) : PointerSupport.Semantics.Algebra Value := fun op name s args =>
  let base := CatSource.Semantics.apply v op name s args
  match op, args with
  | "constructor", [.int z] =>
    if s = ExactRf.vint ∧ name = wireName "specified_Int" then some (.loadedInt (.specified z))
    else if s = ExactRf.addr ∧ name = wireName "addr_pnvi" then some (.address z) else base
  | "constructor", [.typeValue (.ctype ty)] =>
    if s = ExactRf.vint ∧ name = wireName "unspecified_Int" then some (.loadedInt (.unspecified ty)) else base
  | "constructor", [] =>
    if name = wireName "int_ibty" ∧ s = PointerSupport.datatype "IntegerBaseType" then
      some (.typeValue (.integerBase .int))
    else if name = wireName "bool_ity" ∧ s = PointerSupport.datatype "IntegerType" then
      some (.typeValue (.integerType .bool)) else base
  | "constructor", [.typeValue a] => do
    let k ← if s = ExactRf.ctype then some TermSort.ctype
      else if s = PointerSupport.datatype "BasicType" then some TermSort.basicType
      else if s = PointerSupport.datatype "IntegerType" then some TermSort.integerType else none
    Value.typeValue <$> GuardBinding.Semantics.evalCtor name k [a]
  | "add", [.int a,.int b] => some (.int (a+b))
  | "add", [.int a,.int b,.int c] => some (.int (a+b+c))
  | "mul", [.int a,.int b] => some (.int (a*b))
  | "mod", [.int a,.int b] => some (.int (if b = 0 then v.rf.guard.modZero a else a%b))
  | "constructor", [.int k,.address a] =>
    if name == wireName "ptr_pnvi" ∧ s = ExactRf.ptr then some (.pointer ⟨k,a⟩) else base
  | _, _ => base

def eval (v : Valuation) (s : Slice) := evalWith (apply v) s.ast 56

def evalTree (v : Valuation) (s : Slice) := evalTreeWith (apply v) s.ast 56

def satisfied (v : Valuation) (s : Slice) : Bool :=
  s.slots.all (fun q => decide (eval v s q.installed = some (.bool true))) &&
  decide (eval v s s.guard = some (.bool true))

/-- Reported ground-constant assignments are checked against the shared
valuation. Non-ground values, absent values, and unselected arithmetic
parameters are not additional solver constraints. -/
def constantsAgree (v : Valuation) (s : Slice) : Bool :=
  let keys := s.constants.map Prod.fst
  keys == keys.eraseDups && s.constants.all fun (i,j) =>
    (s.ast.app i).any (fun (d,xs) => d.op == "uninterpreted" && xs.isEmpty) &&
    (eval v s i).isSome && decide (eval v s i = eval v s j)

def ground (s : Slice) : Nat → Nat → Bool
  | 0,_ => false
  | fuel+1,i => match s.ast.terms[i]? with
    | some (.int _) => true
    | _ => (s.ast.app i).any (fun (d,xs) =>
      (d.op == "constructor" || d.op == "true" || d.op == "false") && xs.all (ground s fuel))

def occurs (s : Slice) (needle : Nat) : Nat → Nat → Bool
  | 0,_ => false
  | fuel+1,i => i == needle || (s.ast.app i).any (fun (_,xs) => xs.any (occurs s needle fuel))

def decodeConstant (base : Valuation) (s : Slice) (i j : Nat) : Option (String × Value) := do
  let (d, []) ← s.ast.app i | none
  let roots := s.original :: s.primitive :: s.slots.map Slot.installed
  if d.op != "uninterpreted" || !ground s 12 j || !(roots.any (occurs s i 40)) ||
      (Enumerator.termSort s.ast i != Enumerator.termSort s.ast j) then none else
    let x ← eval base s j
    return (d.name,x)

/-- Transport the selected return constants into the CAT environment. The
returned value is the environment to use for *all* later premise checks.
Unobserved coordinates of `base` are not certified by this step. -/
def transport (base : Valuation) (s : Slice) : Option Valuation := do
  let items ← s.constants.mapM (fun (i,j) => decodeConstant base s i j)
  let keys := items.map Prod.fst
  let required := [retName, inputName, nName, ExactRf.Semantics.readValueName 1,
    GuardBinding.Semantics.Decision.minName,GuardBinding.Semantics.Decision.maxName]
  if keys != keys.eraseDups || !(required.all (fun k => keys.contains (wireName k))) then none else
    let get (k : String) := items.lookup k
    let old := base.rf.guard
    let guard := {old with
      bool := fun k => match get k with | some (.bool x) => x | _ => old.bool k
      int := fun k => match get k with | some (.int x) => x | _ => old.int k
      loaded := fun k => match get k with | some (.loadedInt x) => x | _ => old.loaded k}
    let pointer (k : String) := match get k with | some (.pointer x) => x | _ => base.rf.pnvi.pointer k
    let pnvi := {base.rf.pnvi with guard := guard, pointer := pointer}
    return {base with rf := {base.rf with write := {base.rf.write with pnvi}}}

def checkReadouts (v : Valuation) (s : Slice) : Bool :=
  constantsAgree v s &&
  (eval v s s.primitiveValue).isSome && decide (eval v s s.primitive = eval v s s.primitiveValue) &&
  (eval v s s.extracted).isSome && decide (eval v s s.original = eval v s s.extracted)

/-- Admit the return slice only. The same returned environment can be
submitted to the existing checks for the other slices. -/
def admit (base : Valuation) (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration)
    (g : Projected.Execution) : Option Valuation := do
  if !(exact s && agrees s e it g && (core s).isSome) then none else
    let row ← g.source 5
    let bit ← Projected.truth g row.guardValue
    let base := {base with rf := {base.rf with act := fun i => if i == 5 then bit else base.rf.act i}}
    let v ← transport base s
    if satisfied v s && checkReadouts v s then some v else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin
