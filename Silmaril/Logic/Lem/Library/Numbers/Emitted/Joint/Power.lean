module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Installed

/-! # Recover the two branches of the installed rational power -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
open Core Reals
variable {t ss} (d : Standard.Linked t ss)

def ratOp (quotient : Bool) : Numbers.Op (Source.D d) :=
  ⟨"Num",if quotient then "rationalDiv" else "rationalMult",binary Q,
    if quotient then Source.divide t else (· * · : Rat → Rat → Rat)⟩

structure RatMethod (quotient : Bool) where
  sym : d.development.world.frag.Const ⟨0,binary Q⟩
  job : Agreement.provided d (ratOp d quotient).key
  found : d.development.world.lookup (ratOp d quotient).key = some ⟨_,sym⟩

def ratMethod? (quotient : Bool) : Option (RatMethod d quotient) := do
  let k := (ratOp d quotient).key
  let x ← Shallow.value? d.development k ⟨0,binary Q⟩
  if h : x.key = k ∧ Agreement.provided d k then
    return ⟨x.symbol,h.2,(congrArg _ h.1.symm).trans x.found⟩
  else none

abbrev RatMethod.term {d : Standard.Linked t ss} {quotient} (m : RatMethod d quotient) : Source.Expr d (binary Q) :=
  Indreln.Binders.global m.sym

def ratKey : Elaboration.Key := ["Num","rationalPowInteger"]

def ratCheck? := methodAt? (a := Q) d fun k => k == (ratOp d false).key || k == (ratOp d true).key

structure RationalPower where
  on : Adapter.prover t
  pos : PositionAt Q d.development.files.extension
  found : d.development.world.lookup ratKey = some ⟨_,pos.site.symbol⟩
  checked : pos.site.Checked
  accepted : pos.site.check = some checked
  one : source d (pos.site.program checked).initial = (1 : Rat)
  mul : RatMethod d false
  div : RatMethod d true
  product : (ratCheck? d (pos.site.program checked).mul mul.term).isSome
  quotient : (ratCheck? d (pos.site.program checked).div div.term).isSome

def rationalPower? : Option (RationalPower d) := do
  let some pub := Shallow.value? d.development ratKey ⟨0,powAt Q⟩ | none
  let some mul := ratMethod? d false | none
  let some div := ratMethod? d true | none
  (positionsAt Q d.development.files.extension).findSome? fun pos => do
    let s := pos.site
    let some same := d.development.world.symbolEq _ pub.symbol s.symbol | none
    let some q := s.check.attach | none
    let v := s.program q.val
    let z : Rat := source d v.initial
    if h : Adapter.prover t ∧ pub.key = ratKey ∧ z = 1 ∧
        (ratCheck? d v.mul mul.term).isSome ∧ (ratCheck? d v.div div.term).isSome then
      have hit := (congrArg d.development.world.lookup h.2.1.symm).trans pub.found
      return ⟨h.1,pos,(by rw [same.down] at hit; exact hit),q.val,q.property,h.2.2.1,
        mul,div,h.2.2.2.1,h.2.2.2.2⟩
    else none

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
