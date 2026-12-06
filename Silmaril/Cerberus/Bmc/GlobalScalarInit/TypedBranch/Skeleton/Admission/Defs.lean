module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Semantics.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission

open Silmaril.Logic.Smt GuardBinding
open GuardBinding.Semantics.Decision (wireName)
open ExactRf.Semantics (Value)

structure Slot where
  index : Nat
  role : String
  within : Nat
  term : Nat
  deriving BEq

structure Cell where
  term : Nat
  observed : Option (List Nat × Nat)
  deriving BEq

structure Slice where
  iteration : Nat
  slots : List Slot
  cells : List Cell
  ast : MemoryAssertions.Capture

structure Capture where
  functionKey : Nat
  slices : List Slice

def slotOf : SE → Option Slot
  | .list [i,.atom r,l,t] => do return ⟨← natural i,r,← natural l,← natural t⟩
  | _ => none

def cellOf : SE → Option Cell
  | .list [.atom "observed",t,.list args,v] => do return ⟨← natural t,some (← args.mapM natural,← natural v)⟩
  | .list [.atom "unobserved",t] => do return ⟨← natural t,none⟩
  | _ => none

def sliceOf (fn : Nat) : SE → Option Slice
  | .list [.atom "execution",i,.list [.atom "slots",.list ss],.list [.atom "cells",.list cs],
      .list [.atom "sorts",.list sorts],.list [.atom "decls",.list ds],.list [.atom "terms",.list ts]] => do
    let ast ← MemoryAssertions.decodePayload (.atom (toString fn)) (List.replicate 4 (.atom "0")) [] [] sorts ds ts
    return ⟨← natural i,← ss.mapM slotOf,← cs.mapM cellOf,ast⟩
  | _ => none

def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 256*1024 then none else
    let some [.list (.atom "admission-v1" :: .list [.atom "stage",.atom "generic-model-before-block"] ::
      .list [.atom "pin",.atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"] :: .list [.atom "function-key",k] :: ss)] :=
      readForms input.toUTF8.data.toList | none
    let fn ← natural k
    if ss.isEmpty || ss.length > 32 then none else return ⟨fn,← ss.mapM (sliceOf fn)⟩

/-- Only used on the complement of the finite readout domain. These are
completion choices, never attributed to the upstream enumerator model. -/
def extension : CatSource.Semantics.Valuation :=
  { rf := {
    write := {
      pnvi := {
        guard := {
          bool := fun _ => false, int := fun _ => 0, loaded := fun _ => .specified 0
          ctype := fun _ => WritePayload.Semantics.signedInt
          basicType := fun _ => .integer (.signed .int), integerType := fun _ => .signed .int
          integerBase := fun _ => .int, getUnspecifiedInt := fun _ => 0, modZero := fun _ => 0 }
        pointer := fun _ => ⟨0,0⟩, address := fun _ => 0
        location := {baseIndex := fun _ => 0, maxIndex := fun _ => 0, sameLoc := fun _ _ => false} }
      wval := fun _ => .other 0 }
    inverse := fun _ => 0, ty := fun _ => .other, act := fun _ => false, rval := fun _ => .other 0
    selectors := {
      wrongBase := fun _ => .other 0, wrongArray := fun _ => 0
      wrongIntPayload := fun _ => .specified 0, wrongPtrPayload := fun _ => 0
      ptrSpecified := fun _ => false, arraySpecified := fun _ => false
      specifiedArray := fun _ _ => .other 0, wrongArrayContents := fun _ _ => .other 0 } }
    relation := fun _ _ _ => false
    clock := fun _ _ => 0 }

structure Key where
  name : String
  args : List Value
  deriving DecidableEq

inductive Observation where
  | value (value : Value)
  | na
  | nullPointer
  | unobserved
  deriving DecidableEq

abbrev Table := List (Key × Observation)

def Table.lookup (t : Table) (name : String) (args : List Value) : Option Observation :=
  (t.find? (fun (k,_) => decide (k = ⟨name,args⟩))).map Prod.snd

def Table.get (t : Table) (name : String) (args : List Value) : Option Value := do
  let .value v ← t.lookup name args | none
  return v

def Table.insert (t : Table) (k : Key) (v : Observation) : Option Table :=
  match t.lookup k.name k.args with
  | none => some ((k,v)::t)
  | some w => if v = w then some t else none

def ground (a : MemoryAssertions.Capture) : Nat → Nat → Bool
  | 0,_ => false
  | n+1,i => match a.terms[i]? with
    | some (.int _) => true
    | _ => (a.app i).any (fun (d,xs) =>
      (d.op == "constructor" || d.op == "true" || d.op == "false") && xs.all (ground a n))

def groundValue (a : MemoryAssertions.Capture) (i : Nat) : Option Value :=
  if ground a 24 i then ExactRf.Semantics.evalWith (ReturnJoin.apply extension) a 24 i else none

def observation (a : MemoryAssertions.Capture) (i : Nat) : Option Observation :=
  if ExactRf.matchesTree a 4 i (ExactRf.ctor Projected.memOrder "NA") then some .na
  else if ExactRf.matchesTree a 4 i (ExactRf.ctor ExactRf.ptr "null_pnvi") then some .nullPointer
  else Observation.value <$> groundValue a i

def Table.addCell (a : MemoryAssertions.Capture) (t : Table) (c : Cell) : Option Table := do
  let (d,xs) ← a.app c.term
  if d.op == "accessor" && d.name == wireName "get_addr" then do
    let some ([arg],result) := c.observed | none
    if observation a arg != some .nullPointer || Enumerator.termSort a result != some ExactRf.addr then none
    else t.insert ⟨d.name,[]⟩ (← observation a result)
  else if d.op != "uninterpreted" then none else
    match c.observed with
    | none => if xs.isEmpty &&
        (((d.name.startsWith (wireName "r_396_" ) || d.name.startsWith (wireName "dlt_395_")) &&
          a.sorts[d.range]? == some .int) ||
        (d.name.startsWith (wireName "seq_") && a.sorts[d.range]? == some .bool)) then
          t.insert ⟨d.name,[]⟩ .unobserved else none
    | some (args,result) => do
      if (args.map (Enumerator.termSort a)) != d.domain.map (fun j => a.sorts[j]?) ||
        Enumerator.termSort a result != a.sorts[d.range]? then none else
        t.insert ⟨d.name,← args.mapM (groundValue a)⟩ (← observation a result)

def eventVec (i : Nat) := [Value.event i]
def twoEvents (i j : Nat) := [Value.event i,.event j]

def Table.valuation (t : Table) : ReturnJoin.Valuation :=
  let e := extension
  let num name args (fallback : Int) : Int := match t.get name args with | some (.int k) => k | _ => fallback
  let bit name args fallback := match t.get name args with | some (.bool k) => k | _ => fallback
  let addr name args (fallback : Int) : Int := match t.get name args with | some (.address k) => k | _ => fallback
  let load name args fallback := match t.get name args with | some (.loaded k) => k | _ => fallback
  let intload name fallback := match t.get name [] with | some (.loadedInt k) => k | _ => fallback
  let guard := {e.rf.guard with
    bool := fun k => bit k [] (e.rf.guard.bool k)
    int := fun k => num k [] (e.rf.guard.int k)
    loaded := fun k => intload k (e.rf.guard.loaded k)}
  let location : SameLocation.Valuation := {
    baseIndex := fun i => addr (wireName "addr!159") (eventVec i) 0
    maxIndex := fun i => addr (wireName "addr_max!158") (eventVec i) 0
    sameLoc := fun i j => bit (wireName "same_loc!154") (twoEvents i j) false }
  let pointer (k : String) := match t.lookup k [] with
    | some (.value (.pointer p)) => p
    -- The existing PNVI algebra has a total address projection, not a null
    -- tag. Represent the *inactive* null only by the observed selector.
    | some .nullPointer => ⟨0,addr (wireName "get_addr") [] 0⟩
    | _ => e.rf.pnvi.pointer k
  let pnvi : PointerSupport.Semantics.Valuation := {
    guard, pointer, location, address := fun k => addr k [] (e.rf.pnvi.address k) }
  let inverse i := match t.get (wireName "rf_inv!155") (eventVec i) with
    | some (.event k) => if h : k < Branch.Rows then ⟨k,h⟩ else 0
    | _ => 0
  let ty i := match t.get (wireName "etype!161") (eventVec i) with | some (.eventType k) => k | _ => .other
  let write : WritePayload.Semantics.Valuation := {pnvi, wval := fun i => load (wireName "wval!156") (eventVec i) (.other 0)}
  let rf := {e.rf with
    write := write, inverse := inverse, ty := ty
    act := fun i => bit (wireName "guard!162") (eventVec i) false
    rval := fun i => load (wireName "rval!157") (eventVec i) (.other 0)}
  { rf := rf,
    relation := fun k i j => bit (wireName k) (twoEvents i j) false,
    clock := fun k i => num (wireName k) (eventVec i) 0 }

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission
