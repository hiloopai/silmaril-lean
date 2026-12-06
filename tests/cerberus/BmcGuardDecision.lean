module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardValue.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardValue.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit Silmaril.Logic.Smt
open TypedBranch.GuardBinding
open Semantics Semantics.Decision

private def lo : Int := -2147483648
private def hi : Int := 2147483647

private def lookupValue {α : Type} (xs : List (String × α)) (fallback : α) (n : String) : α :=
  ((xs.map fun (key, v) => (wireName key, v)).lookup n).getD fallback

/-- Concrete satisfying valuations of the *queued slice* for both decisions;
not returned by an upstream solver. Unused fallback values are deliberately
not the corresponding specified payloads. -/
private def sample (z : Int) : Valuation :=
  let flag := z == 17
  let x : Int := if flag then 1 else 0
  let y : Int := if flag then 0 else 1
  { bool := lookupValue [(condition, flag)] false
    int := lookupValue [(minName, lo), (maxName, hi), (loadValue,z), (literalValue,17),
      (eqLiteralValue,x), (zeroValue,0), (testedValue,y)] 565
    loaded := lookupValue [(primitive,.specified z), (loadArg,.specified z), (literalArg,.specified 17),
      (eqLiteral,.specified x), (zeroArg,.specified 0), (tested,.specified y)] (.unspecified (.other 3))
    ctype := fun _ => .other 3
    basicType := fun _ => .other 2
    integerType := fun _ => .other 1
    integerBase := fun _ => .other 0
    getUnspecifiedInt := fun _ => -87
    modZero := fun _ => 236 }

private def checked (z : Int) (taken : Bool) (spoof := false) : Option Bool := do
  let c ← TypedBranch.decode (include_str "fixtures/global-reader-branch-typed-v1.sexp")
  let u ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let p ← TypedBranch.Skeleton.decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  let k ← TypedBranch.Skeleton.check c ⟨20,21,6,⟨104⟩,4,4,lo,hi,some 17⟩ 22 u p
  let g ← decode (include_str "fixtures/global-reader-branch-guard-v1.sexp")
  let l ← link k g
  let s ← TypedBranch.GuardValue.site [] c.reader
  let source ← s.value lo hi (.specified z)
  let good := sample z
  let v := if spoof then {good with bool := lookupValue [(condition, !(z == 17))] false} else good
  return decide (Matches g k.shape.body.compare l.guardLoad) &&
    !decide (Matches g (k.shape.body.compare + 1) l.guardLoad) && decide (Bounds v lo hi) &&
    decide (InRange lo hi z) && checkHolds v g &&
    decide (observe v l.guardLoad = some (.loaded (.specified z))) &&
    source == taken && decide (observe v g.positive = some (.bool source))

#guard checked 17 true == some true
#guard checked 18 false == some true
#guard checked lo false == some true
#guard checked hi false == some true
#guard checked 17 false true == some false
#guard checked 18 true true == some false

private def activity (z : Int) (mask : List Bool) (changed : Option Nat := none)
    (reverseRows := false) : Option Bool := do
  let c ← TypedBranch.decode (include_str "fixtures/global-reader-branch-typed-v1.sexp")
  let original ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let p ← TypedBranch.Skeleton.decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  -- Even an equivalent `true ∧ old` is not the exact captured guard.
  let rows := original.rows.map fun r =>
    if some r.id == changed then {r with guard := conj Activity.tt r.guard} else r
  let u := if reverseRows then {original with rows := rows.reverse, ordinary := original.ordinary.reverse}
    else {original with rows}
  let k ← TypedBranch.Skeleton.check c ⟨20,21,6,⟨104⟩,4,4,lo,hi,some 17⟩ 22 u p
  let g ← decode (include_str "fixtures/global-reader-branch-guard-v1.sexp")
  let v := sample z
  if changed.isSome then
    -- The skeleton/provenance alone does not check the guards.
    return !decide (Activity.Matches k g)
  let l ← link k g
  let leanMask := List.ofFn (k.shape.fixed 4 ⟨z,0⟩).active
  let upstreamMask := List.ofFn (Activity.observed k v)
  return decide (Activity.Matches k g) && decide (Matches g k.shape.body.compare l.guardLoad) &&
    checkHolds v g && decide (Bounds v lo hi) && decide (InRange lo hi z) &&
    decide (observe v l.guardLoad = some (.loaded (.specified z))) &&
    leanMask == mask && upstreamMask == mask.map (fun b => some (.bool b))

private def yesMask := [true,true,true,true,false,true]
private def noMask := [true,true,true,false,true,true]

#guard activity 17 yesMask == some true
#guard activity 18 noMask == some true
#guard activity 18 noMask none true == some true
#guard activity 17 noMask == some false
#guard (List.range 6).all (fun id => activity 17 yesMask (some id) == some true)
