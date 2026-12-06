module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit Silmaril.Logic.Smt
open TypedBranch.GuardBinding

private def fixture := include_str "fixtures/global-reader-branch-guard-v1.sexp"

private def withSkeleton (test : ∀ {c : TypedBranch.Capture} {o : Observations} {first : Nat}
    {u : TypedBranch.Skeleton.Upstream} {es : List TypedBranch.Skeleton.Emission},
    TypedBranch.Skeleton.Certificate c o first u es → Capture → Bool) : Option Bool := do
  let c ← TypedBranch.decode (include_str "fixtures/global-reader-branch-typed-v1.sexp")
  let u ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let p ← TypedBranch.Skeleton.decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  let k ← TypedBranch.Skeleton.check c ⟨20,21,6,⟨104⟩,4,4,-2147483648,2147483647,some 17⟩ 22 u p
  let g ← decode fixture
  return test k g

#guard withSkeleton (fun k g =>
  match link k g with
  | none => false
  | some q => g.branchPath == [0,0,1,1] && g.branchUid == 486 && g.conditionUid == 487 &&
    g.decision.slot == 42 && g.support.length == 23 && q.guardLoadId == 2 && q.resultLoadId == 5 &&
    q.rawRhs != q.queuedRhs) == some true

#guard withSkeleton (fun k g =>
  let reject := fun bad => (link k bad).isNone
  reject {g with branchPath := [0,0,1,0]} &&
  reject {g with positive := g.negative, negative := g.positive} &&
  reject {g with negative := g.positive} &&
  reject {g with decision.queued := .list [.atom "implies", .atom "true", g.decision.queued]} &&
  reject {g with decision.queued := eq (.list [.atom "const", .atom "h78", .atom "bool"]) (.atom "true")} &&
  reject {g with support := g.decision :: g.support} &&
  reject {g with support := []} &&
  (match g.loads with
   | [(a,av),(b,bv)] => reject {g with loads := [(a,bv),(b,av)]}
   | _ => false)) == some true

#guard (decode (fixture.replace "(ctor h7370656369666965645f496e74 " "(ctor h78 ")).isNone
#guard (decode (fixture.replace ") 486 487)" ") 486 xyz)")).isNone
