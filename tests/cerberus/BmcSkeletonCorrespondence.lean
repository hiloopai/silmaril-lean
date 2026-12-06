module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch.Skeleton

private def observations : Observations := ⟨20,21,6,⟨104⟩,4,4,-2147483648,2147483647,some 17⟩

private def fixture : Option (TypedBranch.Capture × Upstream × List Emission) := do
  let c ← TypedBranch.decode (include_str "fixtures/global-reader-branch-typed-v1.sexp")
  let u ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let p ← decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  return (c, u, p)

private def renamed (u : Upstream) (f : Nat → Nat) : Upstream :=
  let edges := List.map fun (a,b) => (f a, f b)
  { u with
    rows := (u.rows.map fun a => { a with id := f a.id }).reverse
    initial := (u.initial.map f).reverse
    ordinary := (u.ordinary.map f).reverse
    rawPo := edges u.rawPo
    rawCtrl := edges u.rawCtrl
    po := edges u.po
    asw := edges u.asw
    ctrl := edges u.ctrl }

#guard (do
  let (c,u,p) ← fixture
  let k ← check c observations 22 u p
  return idMap k.bindings) == some [(0,20),(1,21),(2,22),(3,23),(4,24),(5,25)]

#guard (do
  let (c,u,p) ← fixture
  let f := fun i => 100 - i * 7
  let k ← check c observations 22 (renamed u f) ((p.map fun e => {e with aid := f e.aid}).reverse)
  return idMap k.bindings) == some [(100,20),(93,21),(86,22),(79,23),(72,24),(65,25)]

#guard (do
  let (c,u,p) ← fixture
  let [a,b,g,y,n,r] := p | none
  let test := fun es => (check c observations 22 u es).isNone
  let stale := {y with identity.path := [0,0,1,9]}
  let swappedPaths := [{y with identity.path := n.identity.path}, {n with identity.path := y.identity.path}]
  let swappedEmissions := [{y with aid := n.aid}, {n with aid := y.aid}]
  let wrongOwner := {y with identity.key := a.identity.key}
  let wrongOrigin := {a with identity.origin := .store}
  let staleLoc := {y with identity.loc := n.identity.loc}
  let reusedUid := {y with uid := n.uid}
  return test [a,b,g,stale,n,r] && test [a,b,g,n,r] && test ([a,b,g] ++ swappedPaths ++ [r]) &&
    test ([a,b,g] ++ swappedEmissions ++ [r]) && test [a,b,g,wrongOwner,n,r] &&
    test [a,b,g,staleLoc,n,r] && test [a,b,g,reusedUid,n,r] &&
    test [wrongOrigin,b,g,y,n,r] && (check c observations 22 {u with functionKey := 485} p).isNone &&
    (check c observations 22 {u with rawPo := u.rawPo.filter (· != (0,1))} p).isNone) == some true
