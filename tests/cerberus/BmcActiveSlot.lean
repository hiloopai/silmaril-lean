module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch TypedBranch.Skeleton
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision

private def lookup {α : Type} (xs : List (String × α)) (fallback : α) (n : String) : α :=
  ((xs.map fun (key,v) => (wireName key,v)).lookup n).getD fallback

private def guards (z : Int) (badPayload : Bool) : GuardBinding.Semantics.Valuation :=
  let flag := z == 17
  let x : Int := if flag then 1 else 0
  let y : Int := if flag then 0 else 1
  let yes : Int := if flag && !badPayload then 23 else -99
  let no : Int := if !flag && !badPayload then 31 else -99
  { bool := lookup [(condition, flag)] false
    int := lookup [(minName,TargetBounds.low), (maxName,TargetBounds.high), (loadValue,z),
      (literalValue,17), (eqLiteralValue,x), (zeroValue,0), (testedValue,y)] 565
    loaded := lookup [(primitive,.specified z), (loadArg,.specified z), (literalArg,.specified 17),
      (eqLiteral,.specified x), (zeroArg,.specified 0), (tested,.specified y),
      ("_503_547!108",.specified yes), ("_505_559!120",.specified no)] (.unspecified (.other 3))
    ctype := fun _ => .other 3
    basicType := fun _ => .other 2
    integerType := fun _ => .other 1
    integerBase := fun _ => .other 0
    getUnspecifiedInt := fun _ => -87
    modZero := fun _ => 236 }

/-- Admitted toy valuation only. The inactive pointer has a separate index
and arbitrary (wrong) payload; the matrix includes its true self diagonal. -/
private def sample (z : Int) (badPayload forgeInactive : Bool) : PointerSupport.Semantics.Valuation :=
  let yes := z == 17
  let inactive := if yes then 4 else 3
  let index := fun (i : Nat) => if i == inactive then 900 else -73
  let pointer (name : String) : PointerSupport.Semantics.Pointer :=
    if name == wireName (if yes then "_504_558!119" else "_502_546!107") then ⟨9,900⟩ else ⟨1,-73⟩
  ⟨guards z badPayload, pointer, fun _ => -73,
    ⟨index, fun i => index i + 3,
      fun a b => (index a == index b) || (forgeInactive && a == 2 && b == inactive)⟩⟩

private def checkSlot (z : Int) (badPayload forgeInactive : Bool := false) : Option (Bool × Bool × Bool × Bool) := do
  let c ← TypedBranch.decode (include_str "fixtures/global-reader-branch-typed-v1.sexp")
  let u ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let p ← TypedBranch.Skeleton.decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  let g ← GuardBinding.decode (include_str "fixtures/global-reader-branch-guard-v1.sexp")
  let d ← Dependencies.decode (include_str "fixtures/global-reader-branch-dependencies-v1.sexp")
  let m ← MemoryAssertions.decode (include_str "fixtures/global-reader-branch-memory-v1.sexp")
  let b ← TargetBounds.decode (include_str "fixtures/global-reader-branch-bounds-v1.sexp")
  let loc ← SameLocation.decode (include_str "fixtures/global-reader-branch-same-loc-v1.sexp")
  let x ← PointerSupport.decode (include_str "fixtures/global-reader-branch-pointer-v1.sexp")
  let k ← TypedBranch.Skeleton.check c ⟨20,21,6,⟨104⟩,4,4,TargetBounds.low,TargetBounds.high,some 17⟩ 22 u p
  let s ← Dependencies.checkStaticActivity k d g
  let target ← TargetBounds.link s m b
  let linked ← SameLocation.link target loc
  let _ ← PointerSupport.Semantics.attach s linked x
  let v := sample z badPayload forgeInactive
  let mask := (k.shape.fixed 4 ⟨z,0⟩).active
  let ids := (List.ofFn (fun i : Fin Branch.Rows => i)).filter mask
  let inactive := if z == 17 then 4 else 3
  let guardOK := GuardBinding.Semantics.checkHolds v.guard g &&
    decide (GuardBinding.Semantics.observe v.guard b.min.term = some (.bool true)) &&
    decide (GuardBinding.Semantics.observe v.guard b.max.term = some (.bool true)) &&
    ((List.ofFn (GuardBinding.Semantics.Activity.observed k v.guard)) ==
      List.ofFn (fun i => some (.bool (mask i))))
  let pairsOK := loc.entries.all fun p =>
    ((SameLocation.formula loc.ast 8 p.term).map (SameLocation.Formula.eval v.location)) == some true
  let activeOnly := ids.length == 5 && ids.all (fun i => v.location.baseIndex i.val == v.base &&
    v.location.maxIndex i.val == v.base + 3 && ids.all (fun j => v.location.sameLoc i.val j.val)) &&
    v.location.baseIndex inactive != v.base && !(v.location.sameLoc 2 inactive) &&
    !(v.location.sameLoc inactive 5)
  return (guardOK, decide (PointerSupport.Semantics.Holds v x), pairsOK, activeOnly)

#guard checkSlot 17 == some (true,true,true,true)
#guard checkSlot 18 == some (true,true,true,true)
-- A false active payload conjunct cannot be ignored even with the right pointer.
#guard checkSlot 17 true == some (true,false,true,true)
#guard checkSlot 18 true == some (true,false,true,true)
-- Forcing an inactive pair to be same-location contradicts the actual equation here.
#guard checkSlot 17 false true == some (true,true,false,false)
#guard checkSlot 18 false true == some (true,true,false,false)
