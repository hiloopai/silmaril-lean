module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Snapshot.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Snapshot

open TypedBranch.Skeleton

/-- Checked premises about a single projection and independent source value.
`nativeReturn` links the valuation to the reported extraction, not the
extraction to the independent source value. -/
structure Premises (s : Sample) (base : ReturnJoin.Valuation) (aid : Nat) (source : Int)
    (names : Converter.Names) (rval : String) (k : Converter.Checked s.capture names rval) : Prop where
  event : PointerSupport.Semantics.eventId (TypedBranch.GuardBinding.Semantics.Decision.wireName names.event) = some aid
  payload : s.commonRead = source
  min : s.min base aid = TargetBounds.low
  max : s.max base aid = TargetBounds.high
  lower : TargetBounds.low ≤ source
  upper : source ≤ TargetBounds.high
  commonTrue : Converter.ev rval (s.valuation base aid) s.capture k.roots.common = some (.bool true)
  bindTrue : Converter.ev rval (s.valuation base aid) s.capture k.roots.bind = some (.bool true)
  unpackTrue : Converter.ev rval (s.valuation base aid) s.capture k.unpack = some (.bool true)
  returnTrue : Converter.ev rval (s.valuation base aid) s.capture k.roots.ret = some (.bool true)
  nativeReturn : Converter.ev rval (s.valuation base aid) s.capture s.capture.ret =
    some (.loadedInt (.specified s.extracted))

/-- Compare only this captured extraction with the independently checked
source operand. No claim about other valuations or enumerator iterations. -/
theorem extracted_eq_source {s : Sample} {base aid source names rval}
    {k : Converter.Checked s.capture names rval} (p : Premises s base aid source names rval k) :
    s.extracted = source := by
  have h := Converter.return_of_read k (s.valuation base aid) aid source p.event
    (by simp [Sample.valuation, p.payload])
    (show s.min base aid ≤ source by rw [p.min]; exact p.lower)
    (show source ≤ s.max base aid by rw [p.max]; exact p.upper)
    p.commonTrue p.bindTrue p.unpackTrue p.returnTrue
  simpa using p.nativeReturn.symm.trans h

def certify (s : Sample) (base : ReturnJoin.Valuation) (aid : Nat) (source : Int)
    (names : Converter.Names) (rval : String) (minusOne : Nat) : Option (PLift (s.extracted = source)) := do
  if !s.supports names then none else pure ()
  let k ← Converter.check s.capture names rval minusOne
  let ev := Converter.ev rval (s.valuation base aid) s.capture
  if h : PointerSupport.Semantics.eventId (TypedBranch.GuardBinding.Semantics.Decision.wireName names.event) = some aid ∧
      s.commonRead = source ∧ s.min base aid = TargetBounds.low ∧ s.max base aid = TargetBounds.high ∧
      TargetBounds.low ≤ source ∧ source ≤ TargetBounds.high ∧
      ev k.roots.common = some (.bool true) ∧ ev k.roots.bind = some (.bool true) ∧
      ev k.unpack = some (.bool true) ∧ ev k.roots.ret = some (.bool true) ∧
      ev s.capture.ret = some (.loadedInt (.specified s.extracted)) then
    let ⟨e,p,l,u,lo,hi,cm,b,d,r,n⟩ := h
    some ⟨extracted_eq_source (k := k) ⟨e,p,l,u,lo,hi,cm,b,d,r,n⟩⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Snapshot
