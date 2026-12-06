module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit Silmaril.Logic.Smt
open TypedBranch.Skeleton TypedBranch.GuardBinding Semantics

private def wire := include_str "fixtures/global-reader-branch-bounds-v1.sexp"

private def setup (f : TargetBounds.Capture → TargetBounds.Capture := id)
    (mem : MemoryAssertions.Capture → MemoryAssertions.Capture := id)
    (lo : Int := TargetBounds.low) : Option Bool := do
  let c ← TypedBranch.decode (include_str "fixtures/global-reader-branch-typed-v1.sexp")
  let u ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let p ← TypedBranch.Skeleton.decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  let g ← TypedBranch.GuardBinding.decode (include_str "fixtures/global-reader-branch-guard-v1.sexp")
  let d ← Dependencies.decode (include_str "fixtures/global-reader-branch-dependencies-v1.sexp")
  let m ← MemoryAssertions.decode (include_str "fixtures/global-reader-branch-memory-v1.sexp")
  let b ← TargetBounds.decode wire
  let k ← check c ⟨20,21,6,⟨104⟩,4,4,lo,TargetBounds.high,some 17⟩ 22 u p
  let s ← Dependencies.checkStaticActivity k d g
  return (TargetBounds.link s (mem m) (f b)).isSome

#guard setup id == some true
#guard setup id id (-20) == some false
#guard setup (fun b => {b with min.installedSlot := 3}) == some false
#guard setup (fun b => {b with bits := 64}) == some false
#guard setup (fun b => {b with min.term := eq (Decision.iv "other-min") (Decision.lit TargetBounds.low)}) == some false
#guard setup (fun b => {b with min.term := eq (Decision.iv Decision.minName) (Decision.lit (-2147483647))}) == some false
private def changedSignature (m : MemoryAssertions.Capture) : MemoryAssertions.Capture :=
  let sym := Decision.wireName Decision.minName
  {m with decls := m.decls.map fun d => if d.name == sym then {d with domain := [d.range]} else d}

#guard setup id changedSignature == some false
#guard (TargetBounds.decode (wire.replace "signed-int" "unsigned-int")).isNone
#guard (TargetBounds.decode (wire.replace "after-solver-add" "before-solver-add")).isNone

private def value (lo hi : Int) : Valuation :=
  { bool := fun _ => false
    int := fun n => if n == Decision.wireName Decision.minName then lo else hi
    loaded := fun _ => .unspecified (.other 0)
    ctype := fun _ => .other 0
    basicType := fun _ => .other 0
    integerType := fun _ => .other 0
    integerBase := fun _ => .other 0
    getUnspecifiedInt := fun _ => 17
    modZero := fun _ => -4 }

private def observeSetup (lo hi : Int) : Option (Bool × Bool) := do
  let b ← TargetBounds.decode wire
  let v := value lo hi
  return ((← (← observe v b.min.term).asBool), (← (← observe v b.max.term).asBool))

#guard observeSetup TargetBounds.low TargetBounds.high == some (true,true)
#guard observeSetup 0 TargetBounds.high == some (false,true)
#guard observeSetup TargetBounds.low 0 == some (true,false)
