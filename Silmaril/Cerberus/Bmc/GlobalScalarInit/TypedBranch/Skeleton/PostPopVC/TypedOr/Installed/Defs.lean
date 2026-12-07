module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Defs

/-! # Realization of the installed scalar accessor slice

Two exact installed roots are reflected into `GuardBinding.Semantics`.
The model is shared over the reflected terms, but no agreement is claimed
outside the scalar fragment recognized here. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Installed

open Silmaril.Logic.Smt (SE)
open Replay (Model loadedKey loadedSort specifiedCtor intDenote loadedDenote eqTerm andTerm recognized meaning)
open Replay.Scoped (notTerm loadedSchema)
open GuardBinding.Semantics (Valuation Loaded)

def scalar (s : SE) (name : String) : SE :=
  .list [s, .list [.atom "uf", .atom name, .list [], s], .list []]

def scalarName (s : SE) : SE → Option String
  | .list [t, .list [.atom "uf", .atom name, .list [], r], .list []] =>
      if t = s ∧ r = s ∧ symbol name then some name else none
  | _ => none

def integerLiteral (z : Int) : SE :=
  .list [intSort, .list [.atom "int-lit", .atom (toString z)], .list []]

def specified (z : Int) : SE := .list [loadedSort, specifiedCtor, .list [integerLiteral z]]

def getIntKey : SE := .list [.atom "access", loadedKey, .atom "0", .atom "0"]
def getInt (x : SE) : SE := .list [intSort, getIntKey, .list [x]]

def fromScalar {α : Type} (s : SE) (f : String → α) (fallback : SE → α) (t : SE) : α :=
  (scalarName s t).elim (fallback t) f

def smtName (name : String) : String := String.ofList ('h' :: name.toList.drop 1)

def scalarModel (v : Valuation) (fallback : Model) : Model :=
  { fallback with
    loaded := fromScalar loadedSort (v.loaded ∘ smtName) fallback.loaded
    integer := fromScalar intSort (v.int ∘ smtName) fallback.integer }

/-- The registered accessor is total on `Loaded`. On the matching constructor
it returns the payload; on `.unspecified c` it uses the valuation's same fixed
`getUnspecifiedInt c` at every occurrence. This finite bridge covers constant
operands and the literal constructor payload of the installed slice. Arbitrary
nested mixed terms are not claimed to agree with the existing SMT evaluator. -/
def projectInt (v : Valuation) (scalars : Model) : SE → Int
  | t@(.list [ty,key,.list [x]]) =>
      if ty = intSort ∧ key = getIntKey then v.field (loadedDenote scalars x)
      else scalars.integer t
  | t => scalars.integer t

def realize (v : Valuation) (fallback : Model) : Model :=
  let scalars := scalarModel v fallback
  { scalars with integer := projectInt v scalars }

structure Slice where
  loaded : String
  read : String
  payload : Int

def orPair (x y : SE) : SE :=
  .list [boolSort, .list [.atom "op", .atom "or", .list [boolSort,boolSort], boolSort], .list [x,y]]

def readTerm (s : Slice) : SE :=
  let x := scalar loadedSort s.loaded
  orPair (notTerm (recognized x)) (andTerm [recognized x, eqTerm intSort (scalar intSort s.read) (getInt x)])

def bindingTerm (s : Slice) : SE := eqTerm loadedSort (scalar loadedSort s.loaded) (specified s.payload)

def smtLoaded : SE := .list [.atom "datatype", .atom "h4c6f616465645f496e74"]
def lowerLoaded (s : Slice) : SE := .list [.atom "const", .atom (smtName s.loaded), smtLoaded]
def lowerRead (s : Slice) : SE := .list [.atom "const", .atom (smtName s.read), .atom "int"]
def lowerTest (s : Slice) : SE := .list [.atom "is", .atom "h7370656369666965645f496e74", lowerLoaded s]
def lowerGet (s : Slice) : SE := .list [.atom "field", .atom "h6765745f496e74", .atom "int", lowerLoaded s]
def lowerInt (s : Slice) : SE := .list [.atom "numeral", .atom (toString s.payload)]
def lowerReadTerm (s : Slice) : SE := .list [.atom "or", .list [.atom "not", lowerTest s],
  .list [.atom "and", lowerTest s, .list [.atom "eq", lowerRead s, lowerGet s]]]
def lowerBindingTerm (s : Slice) : SE := .list [.atom "eq", lowerLoaded s,
  .list [.atom "ctor", .atom "h7370656369666965645f496e74", smtLoaded, lowerInt s]]

structure Binding (p : LinkedPacket) where
  slice : Slice
  readRef : Nat
  bindingRef : Nat
  readRoot : p.roots[167]? = some readRef
  bindingRoot : p.roots[169]? = some bindingRef
  readMeaning : meaning p.nodes readRef = some (readTerm slice)
  bindingMeaning : meaning p.nodes bindingRef = some (bindingTerm slice)
  names : symbol slice.loaded = true ∧ symbol slice.read = true

/-- Check both ordered slots and the exact shared reference used by the
negative tester, positive tester, accessor, and binding. Expanded terms are
checked in addition to reference identity, not in place of the joins. -/
def link (p : LinkedPacket) : Option (Binding p) := do
  guard (p.packet.datatypes.contains loadedSchema)
  let r ← p.roots[167]?
  let b ← p.roots[169]?
  let rn ← p.nodes[r]?
  let bn ← p.nodes[b]?
  let [notRef,andRef] := rn.kids | none
  let [x,ctor] := bn.kids | none
  let notNode ← p.nodes[notRef]?
  let andNode ← p.nodes[andRef]?
  let [negatedTest] := notNode.kids | none
  let [positiveTest,loadedEq] := andNode.kids | none
  guard (negatedTest == positiveTest)
  let tester ← p.nodes[positiveTest]?
  guard (tester.kids == [x])
  let q ← p.nodes[loadedEq]?
  let [n,accessor] := q.kids | none
  let acc ← p.nodes[accessor]?
  guard (acc.kids == [x])
  let cn ← p.nodes[ctor]?
  let [lit] := cn.kids | none
  let number ← p.nodes[lit]?
  let .list [.atom "int-lit", .atom raw] := number.key | none
  let z ← raw.toInt?
  let xn ← p.nodes[x]?
  let nn ← p.nodes[n]?
  let ln ← scalarName loadedSort xn.expanded
  let nn ← scalarName intSort nn.expanded
  let s : Slice := ⟨ln,nn,z⟩
  if h : p.roots[167]? = some r ∧ p.roots[169]? = some b ∧
      meaning p.nodes r = some (readTerm s) ∧ meaning p.nodes b = some (bindingTerm s) ∧
      symbol ln = true ∧ symbol nn = true then
    return ⟨s,r,b,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  else none

structure Result where
  packet : LinkedPacket
  binding : Binding packet

def validate (dag asserted : ByteArray) : Option Result := do
  let p ← decodeLinked true dag
  let a ← Asserted.decode asserted
  guard (Asserted.check p a)
  let b ← link p
  guard (a.leaves.any (fun l => l.source == .slot 167 && l.conclusion == b.readRef) &&
    a.leaves.any (fun l => l.source == .slot 169 && l.conclusion == b.bindingRef))
  return ⟨p,b⟩

/-- Exact restriction of `Replay.InputsHold` to the two installed slots. -/
def SliceInputs (p : LinkedPacket) (m : Model) : Prop :=
  ∀ i k t, (i = 167 ∨ i = 169) → Asserted.sourceRef p (.slot i) = some k →
    meaning p.nodes k = some t → Replay.eval m t

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Installed
