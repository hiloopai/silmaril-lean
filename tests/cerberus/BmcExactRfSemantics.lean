module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Thms
import tests.cerberus.BmcWritePayloadSemantics
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Defs
meta import tests.cerberus.BmcWritePayloadSemantics

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch TypedBranch.Skeleton
open GuardBinding.Semantics (Loaded)
open GuardBinding.Semantics.Decision (wireName)
open ExactRf.Semantics

private def sample (z : Int) (result : Loaded) (gi ri : Event) (alternate : Bool) : Valuation :=
  let w := CerberusBmcTest.sampleWrites z false false false
  let g := {w.guard with loaded := fun n =>
    if n == (wireName (readValueName 1)) then result else w.guard.loaded n}
  let w := {w with pnvi := {w.pnvi with guard := g}}
  { write := w
    inverse := fun i => if i == 2 then gi else ri
    ty := fun i => if i == 2 || i == 5 then .load else .store
    act := fun i => if i == 3 then z == 17 else if i == 4 then z != 17 else true
    rval := fun i => .int (if i == 2 then .specified z else result)
    selectors := {
      wrongBase := fun i => if alternate then .other i else .integer (.specified 544)
      wrongArray := fun _ => if alternate then 41 else 83
      wrongIntPayload := fun i => .specified i
      wrongPtrPayload := fun _ => if alternate then 106 else 23
      ptrSpecified := fun _ => alternate
      arraySpecified := fun _ => alternate
      specifiedArray := fun _ i => .integer (.specified (i+789))
      wrongArrayContents := fun _ _ => .other 82 } }

private def checkSample (z : Int) (result : Loaded) (gi ri : Event)
    (alternate : Bool := false) (mutate : Valuation → Valuation := id) : Option (Bool × Bool) := do
  let c ← TypedBranch.decode (include_str "fixtures/global-reader-branch-typed-v1.sexp")
  let u ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let p ← TypedBranch.Skeleton.decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  let g ← GuardBinding.decode (include_str "fixtures/global-reader-branch-guard-v1.sexp")
  let d ← Dependencies.decode (include_str "fixtures/global-reader-branch-dependencies-v1.sexp")
  let m ← MemoryAssertions.decode (include_str "fixtures/global-reader-branch-memory-v1.sexp")
  let b ← TargetBounds.decode (include_str "fixtures/global-reader-branch-bounds-v1.sexp")
  let loc ← SameLocation.decode (include_str "fixtures/global-reader-branch-same-loc-v1.sexp")
  let ps ← PointerSupport.decode (include_str "fixtures/global-reader-branch-pointer-v1.sexp")
  let ws ← WritePayload.decode (include_str "fixtures/global-reader-branch-write-payload-v1.sexp")
  let rf ← ExactRf.decode (include_str "fixtures/global-reader-branch-exact-rf-v1.sexp")
  let k ← check c ⟨20,21,6,⟨104⟩,4,4,TargetBounds.low,TargetBounds.high,some 17⟩ 22 u p
  let joint ← Dependencies.checkStaticActivity k d g
  let target ← TargetBounds.link joint m b
  let same ← SameLocation.link target loc
  let ptr ← PointerSupport.Semantics.attach joint same ps
  let lw ← WritePayload.link ptr ws
  let _ ← WritePayload.Semantics.attach lw
  let lr ← ExactRf.link joint m rf
  let _ ← ExactRf.Semantics.attach lr
  let v := mutate (sample z result gi ri alternate)
  let setup := decide (GuardBinding.Semantics.observe v.guard b.min.term = some (.bool true)) &&
    decide (GuardBinding.Semantics.observe v.guard b.max.term = some (.bool true))
  let previous := setup && GuardBinding.Semantics.checkHolds v.guard g &&
    decide (PointerSupport.Semantics.Holds v.pnvi ps) && decide (WritePayload.Semantics.Holds v.write ws)
  return (previous, decide (Holds v rf))

#guard checkSample 17 (.specified 23) 1 3 == some (true,true)
#guard checkSample 17 (.specified 23) 1 3 true == some (true,true)
-- False branch: the isolated RF obligations allow the initial write to
-- supply the out-of-prefix (but in-range) guard read. CAT is not checked here.
#guard checkSample 18 (.specified 31) 0 4 == some (true,true)
#guard checkSample 18 (.specified 31) 0 4 true == some (true,true)
#guard checkSample 17 (.specified (-555)) 1 0 == some (true,true)
#guard checkSample 17 (.specified 607) 1 4 == some (true,false)
#guard checkSample 18 (.specified 607) 0 3 == some (true,false)
#guard checkSample 17 (.specified 23) 1 2 == some (true,false)
#guard checkSample 17 (.specified 23) 1 5 == some (true,false)
#guard checkSample 17 (.specified 31) 1 3 == some (true,false)
#guard checkSample 18 (.specified 31) 1 4 == some (true,false)
#guard checkSample 17 (.specified 2147483648) 1 0 == some (true,false)
#guard checkSample 17 (.unspecified WritePayload.Semantics.signedInt) 1 0 == some (true,false)
#guard checkSample 17 (.specified 23) 1 3 false (fun v => {v with act := fun _ => false}) == some (true,false)
#guard checkSample 17 (.specified 23) 1 3 false (fun v => {v with ty := fun _ => .store}) == some (true,false)
#guard checkSample 17 (.specified 23) 1 3 false (fun v => {v with rval := fun i => v.rval (if i == 5 then 2 else i)}) ==
  some (true,false)

private def wrongLocation (v : Valuation) : Valuation :=
  { v with write := { v.write with pnvi := { v.pnvi with
    location := { v.pnvi.location with sameLoc := fun i j => !(i == 5 && j == 3) } } } }

#guard checkSample 17 (.specified 23) 1 3 false wrongLocation == some (true,false)

-- Scalar lookup has a base arm independent of offset; the actual address
-- equations, not the local RF bit, reject this changed source base.
private def shiftedBase (v : Valuation) : Valuation :=
  { v with write := { v.write with pnvi := { v.pnvi with
    location := { v.pnvi.location with baseIndex := fun i => if i == 3 then 92 else 91 } } } }

#guard checkSample 17 (.specified 23) 1 3 false shiftedBase == some (false,true)
