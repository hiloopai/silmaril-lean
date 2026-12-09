module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch TypedBranch.Skeleton
open GuardBinding.Semantics.Decision
open WritePayload.Semantics (Valuation LoadedTy signedInt)

namespace CerberusBmcTest

@[expose] public def sampleLookup {α : Type} (xs : List (String × α)) (fallback : α) (n : String) : α :=
  ((xs.map fun (key,v) => (wireName key,v)).lookup n).getD fallback

@[expose] public def sampleWrites (z : Int) (inactiveUnspecified wrongResult wrongField : Bool) :
    WritePayload.Semantics.Valuation :=
  let chosen := z == 17
  let x : Int := if chosen then 1 else 0
  let y : Int := if chosen then 0 else 1
  let elsewhere := if inactiveUnspecified then .unspecified signedInt else .specified (-201)
  let yes := if chosen then .specified 23 else elsewhere
  let no := if chosen then elsewhere else .specified 31
  -- Widths are zero and remainder defaults arbitrary; the proof must not
  -- rely on them, on the unsigned flag, or on an unspecified accessor.
  let guard : GuardBinding.Semantics.Valuation := {
    bool := sampleLookup [(condition,chosen), (unsignedName,true)] false
    int := sampleLookup [(minName,TargetBounds.low), (maxName,TargetBounds.high), (loadValue,z),
      (literalValue,17), (eqLiteralValue,x), (zeroValue,0), (testedValue,y),
      ("n_457_513!74", if wrongField then 99 else 17),
      ("n_457_548!109", if chosen then 23 else 607),
      ("n_457_560!121", if chosen then 607 else 31)] 0
    loaded := sampleLookup [(primitive,.specified z), (loadArg,.specified z), (literalArg,.specified 17),
      (eqLiteral,.specified x), (zeroArg,.specified 0), (tested,.specified y),
      ("_510_512!73",.specified 17), ("_503_547!108", yes), ("_505_559!120", no)] (.unspecified (.other 3))
    ctype := fun _ => .other 3
    basicType := fun _ => .other 2
    integerType := fun _ => .other 1
    integerBase := fun _ => .other 0
    getUnspecifiedInt := fun _ => -87
    modZero := fun _ => 236 }
  let inactiveValue := if inactiveUnspecified then .unspecified signedInt else .specified 607
  let selectedValue := .specified (if wrongResult then -70 else if chosen then 23 else 31)
  ⟨⟨guard, fun _ => ⟨1,91⟩, fun _ => 91, ⟨fun _ => 91, fun _ => 94, fun _ _ => true⟩⟩,
    fun a => match a with
      | 0 => .int (.unspecified signedInt)
      | 1 => .int (.specified 17)
      | 3 => .int (if chosen then selectedValue else inactiveValue)
      | 4 => .int (if chosen then inactiveValue else selectedValue)
      | _ => .other 0⟩

end CerberusBmcTest

private def checked (z : Int) (inactiveUnspecified wrongResult wrongField wrongInactive : Bool := false) :
    Option (Bool × Bool × Bool × LoadedTy) := do
  let c ← TypedBranch.decode (include_str "fixtures/global-reader-branch-typed-v1.sexp")
  let u ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let p ← TypedBranch.Skeleton.decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  let g ← GuardBinding.decode (include_str "fixtures/global-reader-branch-guard-v1.sexp")
  let d ← Dependencies.decode (include_str "fixtures/global-reader-branch-dependencies-v1.sexp")
  let m ← MemoryAssertions.decode (include_str "fixtures/global-reader-branch-memory-v1.sexp")
  let b ← TargetBounds.decode (include_str "fixtures/global-reader-branch-bounds-v1.sexp")
  let l ← SameLocation.decode (include_str "fixtures/global-reader-branch-same-loc-v1.sexp")
  let pcap ← PointerSupport.decode (include_str "fixtures/global-reader-branch-pointer-v1.sexp")
  let x ← WritePayload.decode (include_str "fixtures/global-reader-branch-write-payload-v1.sexp")
  let k ← check c ⟨20,21,6,⟨104⟩,4,4,TargetBounds.low,TargetBounds.high,some 17⟩ 22 u p
  let joint ← Dependencies.checkStaticActivity k d g
  let target ← TargetBounds.link joint m b
  let loc ← SameLocation.link target l
  let pointers ← PointerSupport.Semantics.attach joint loc pcap
  let w ← WritePayload.link pointers x
  let _ ← WritePayload.Semantics.attach w
  let selected := if z == 17 then 3 else 4
  let inactive := if z == 17 then 4 else 3
  let good := CerberusBmcTest.sampleWrites z inactiveUnspecified wrongResult wrongField
  let v := if wrongInactive then {good with wval := fun i => if i == inactive then .other 40 else good.wval i}
    else good
  let setup := decide (GuardBinding.Semantics.observe v.guard b.min.term = some (.bool true)) &&
    decide (GuardBinding.Semantics.observe v.guard b.max.term = some (.bool true))
  let old := setup && GuardBinding.Semantics.checkHolds v.guard g &&
    decide (PointerSupport.Semantics.Holds v.pnvi pcap)
  let values := decide (v.wval 0 = .int (.unspecified signedInt)) && decide (v.wval 1 = .int (.specified 17)) &&
    decide (v.wval selected = .int (.specified (if z == 17 then 23 else 31)))
  return (old, decide (WritePayload.Semantics.Holds v x), values, v.wval inactive)

#guard checked 17 == some (true,true,true,.int (.specified 607))
#guard checked 18 == some (true,true,true,.int (.specified 607))
#guard checked 17 true == some (true,true,true,.int (.unspecified signedInt))
#guard checked 18 true == some (true,true,true,.int (.unspecified signedInt))
#guard checked 17 false true == some (true,false,false,.int (.specified 607))
#guard checked 18 false true == some (true,false,false,.int (.specified 607))
#guard checked 17 false false true == some (true,false,true,.int (.specified 607))
-- Inactive is not tied to its literal, but its own Common equality still applies.
#guard checked 18 false false false true == some (true,false,true,.other 40)
