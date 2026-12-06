module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision.Defs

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
  let good := sample z
  let v := if spoof then {good with bool := lookupValue [(condition, !(z == 17))] false} else good
  return decide (Matches g k.shape.body.compare l.guardLoad) &&
    !decide (Matches g (k.shape.body.compare + 1) l.guardLoad) && decide (Bounds v lo hi) &&
    decide (InRange lo hi z) && checkHolds v g &&
    decide (observe v l.guardLoad = some (.loaded (.specified z))) &&
    decide (observe v g.positive = some (.bool taken))

#guard checked 17 true == some true
#guard checked 18 false == some true
#guard checked lo false == some true
#guard checked hi false == some true
#guard checked 17 false true == some false
#guard checked 18 true true == some false
