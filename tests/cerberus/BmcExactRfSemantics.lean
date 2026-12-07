module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.ReadBinding.Guard.Linked.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics.Defs
import Mathlib.Tactic.FinCases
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

-- Independent finite operand table for the pinned true arm. These facts do
-- not evaluate the RF root; the chosen source varies on both actual roots.
private def scalarPayload (i : Event) : Loaded :=
  if i == 0 then .unspecified WritePayload.Semantics.signedInt else
  .specified (if i == 1 then 17 else if i == 3 then 23 else 607)

private def scalarRead (i : Event) : Loaded := .specified (if i == 2 then 17 else 23)

private def scalarWitness (source : Event) : Silmaril.Cerberus.Bmc.BaseWitness.Witness Branch.Rows :=
  ⟨fun i => if i == 2 || i == 5 then .load else .store, fun _ _ => true, fun _ => source,
    fun i => i.val, ⟨(· == 0), fun _ _ => false, fun _ => true, fun _ => some true,
      fun i s => decide (scalarRead i = scalarPayload s)⟩⟩

private def scalarActive (i : Event) : Bool := i != 4

private def scalarSample (source : Event) := sample 17 (.specified 23) source source false

private theorem scalarSpecialization (r : Read) (source : Event) :
    ScalarReadSpecializes (scalarSample source) r source (scalarWitness source) scalarActive := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, scalarRead (readEvent r), ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (fin_cases r <;> fin_cases source <;> decide +kernel)
    | intro h
      refine ⟨scalarPayload source, ?_, ?_, ?_⟩
      · have value : typeAt source = .store →
            (scalarSample source).write.wval source.val = WritePayload.Semantics.LoadedTy.int (scalarPayload source) := by
          fin_cases source <;> decide +kernel
        exact value h
      · fin_cases r <;> fin_cases source <;> decide +kernel
      · intro _
        rfl

private def checkSample (z : Int) (result : Loaded) (gi ri : Event)
    (alternate : Bool := false) (mutate : Valuation → Valuation := id)
    (checkScalarTable : Bool := false) : Option (Bool × Bool) := do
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
  let write ← WritePayload.Semantics.attach lw
  let lr ← ExactRf.link joint m rf
  let attached ← ExactRf.Semantics.attach lr
  if checkScalarTable then
    let roots ← rf.ast.groups.lookup "rf"
    if roots.map (fun p => (p.aid, p.genericSlot, p.queueSlot)) != [(2,180,182),(5,181,183)] then
      none else pure ()
    let localBits := fun r : Read => List.ofFn fun src => (scalarWitness src).checkRead scalarActive (readEvent r)
    let _correspondence := fun (r : Read) (src : Event) =>
      attached.scalarReadCheck_iff _ r src _ _ (scalarSpecialization r src)
    let observed := fun r : Read => List.ofFn fun src : Event =>
      decide (evalTerm (scalarSample src) rf "rf" (readEvent r) = some (.bool true))
    if localBits 0 != [true,true,false,false,false,false] ||
        localBits 1 != [true,false,false,true,false,false] ||
        observed 0 != localBits 0 || observed 1 != localBits 1 then none else pure ()
  let v := mutate (sample z result gi ri alternate)
  let setup := decide (GuardBinding.Semantics.observe v.guard b.min.term = some (.bool true)) &&
    decide (GuardBinding.Semantics.observe v.guard b.max.term = some (.bool true))
  let previous := setup && GuardBinding.Semantics.checkHolds v.guard g &&
    decide (PointerSupport.Semantics.Holds v.pnvi ps) && decide (WritePayload.Semantics.Holds v.write ws)
  if prior : previous = true then
    if hs : Holds v rf then
      have prem : ((TargetBounds.Holds b v.guard ∧ GuardBinding.Semantics.checkHolds v.guard g = true) ∧
          PointerSupport.Semantics.Holds v.pnvi ps) ∧ WritePayload.Semantics.Holds v.write ws := by
        simpa only [previous, setup, Bool.and_eq_true, decide_eq_true_eq, TargetBounds.Holds, and_assoc] using prior
      have _linked := Projected.guardPremises_of_linked attached ptr write target v hs prem.1.2 prem.2
        prem.1.1.1 ((GuardBinding.Semantics.holds_iff_check _ _).2 prem.1.1.2)
      return (true,true)
    else return (true,false)
  else return (false, decide (Holds v rf))

#guard checkSample 17 (.specified 23) 1 3 (checkScalarTable := true) == some (true,true)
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

/-- A valuation for regression only. It is not asserted to be an upstream
enumerator model or to satisfy anything beyond the checked formulas. -/
private def catSample (v : Valuation) (coClk : Nat → Int) : CatSource.Semantics.Valuation :=
  let active a b := v.act a && v.act b
  let sb a b := active a b && CatSource.seqPairs.contains (a,b)
  let rf a b := v.ty b == .load && (v.inverse b).val == a
  let co a b := decide (coClk a < coClk b) && v.ty a == .store && v.ty b == .store && v.pnvi.location.sameLoc a b
  let mo a b := active a b && co a b
  let fr a b := active a b && a != b && (List.range 6).any (fun i => v.act i && rf i a && mo i b)
  let eco a b := active a b && (rf a b || mo a b || fr a b ||
    (List.range 6).any (fun i => v.act i && (mo a i || fr a i) && rf i b))
  let hb a b := active a b && (a != 0) && decide (a < b)
  { rf := v
    clock := fun name i => if name == "co_clk!153" then coClk i else i
    relation := fun name a b =>
      if name == "po!152" then CatSource.seqPairs.contains (a,b)
      else if name == "sb!183" then sb a b
      else if name == "hb!177" || name == "hb!145" then hb a b
      else if name == "fr!175" then fr a b
      else if name == "mo!176" then mo a b
      else if name == "eco!174" then eco a b
      else false }

private def catSampleCheck (v : Valuation) (clocks : Nat → Int := Int.ofNat)
    (remove : Option (String × Nat × Nat) := none) : Option Bool := do
  let c ← CatSource.decode (include_str "fixtures/global-reader-branch-cat-source-v1.sexp")
  let es := c.entries.filter (fun e => some e.ends != remove)
  return CatSource.Semantics.checkHolds (catSample v clocks) {c with entries := es}

#guard catSampleCheck (sample 17 (.specified 23) 1 3 false) == some true
#guard catSampleCheck (sample 17 (.specified 23) 1 3 true) (fun i => 37 * i) == some true
#guard catSampleCheck (sample 18 (.specified 31) 0 4 false) == some false
#guard catSampleCheck (sample 18 (.specified 31) 0 4 false) Int.ofNat (some ("coh",1,1)) == some true

-- Forging the *ordered* write/write location can suppress the co edge
-- needed to exclude an initial guard source. The actual location clauses
-- reject it even though the read/write RF location bit remains true.
private def forgedWW (v : Valuation) : Valuation :=
  {v with write := {v.write with pnvi := {v.pnvi with location := {v.pnvi.location with
    sameLoc := fun i j => if i == 0 && j == 1 then false else v.pnvi.location.sameLoc i j}}}}

private def locationSampleCheck (v : Valuation) : Option Bool := do
  let c ← SameLocation.decode (include_str "fixtures/global-reader-branch-same-loc-v1.sexp")
  return c.entries.all fun p =>
    ((SameLocation.formula c.ast 8 p.term).map (SameLocation.Formula.eval v.pnvi.location)) == some true

#guard locationSampleCheck (sample 17 (.specified 23) 1 3 false) == some true
#guard catSampleCheck (forgedWW (sample 18 (.specified 31) 0 4 false)) == some true
#guard locationSampleCheck (forgedWW (sample 18 (.specified 31) 0 4 false)) == some false
#guard catSampleCheck (sample 17 (.specified 17) 1 1 false) == some false
#guard catSampleCheck (sample 17 (.specified 17) 1 1 false) Int.ofNat (some ("coh",3,3)) == some true
#guard catSampleCheck (sample 17 (.specified 23) 1 3 false) (fun i => if i == 3 then 1 else i) == some false
#guard catSampleCheck (sample 17 (.specified 23) 1 3 false) (fun i => if i == 1 then 4 else i) == some false
