module

import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Defs
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Taint.Reader.Defs
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Taint.Reader.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch.Prefixed.Chain.Producer TypedBranch.Skeleton
open Silmaril.Cerberus

private def typed := include_str "fixtures/global-reader-branch-typed-v1.sexp"

private def sampled (b : Branch.Body) : Output :=
  ⟨b.walk.actions.map (fun a => (a.id, a.guard ⟨17,23⟩)), b.walk.order⟩

-- Independent empty-prefix provenance and skeleton. No child cache is needed
-- for this case. The normalized suffix supplies the guards, not the skeleton.
#guard (do
  let c ← TypedBranch.decode typed
  let q ← TypedBranch.Prefixed.Chain.check c.projection 0
  let u ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let es ← decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  let reader := es.filter (fun e => e.identity.root == .reader && e.identity.key == c.projection.reader.key)
  let t : Tables := ⟨fun p => (reader.find? (fun e => e.identity.path == p)).map Emission.uid,
    fun k => (reader.find? (fun e => e.uid == k)).map Emission.aid, fun _ => none⟩
  let ending := sampled (c.reader.body 2)
  let out ← walk t ending q.body.spine []
  let ids ← q.body.rows.mapM (fun r => t.leaf r.1)
  return (out.ids, out.po) == (ids, u.rawPo.filter (fun (a,b) => ids.contains a && ids.contains b))) == some true

open Core in
private def insertStores (p : TypedProfile.FileProjection) : Option TypedProfile.FileProjection := do
  let some (.procedure loc marker rt args suffix) := p.file.funs.lookup p.reader | none
  let store (value : Int) : Body := .mk [] (.bound (.mk [] (.action (.mk .pos (.mk .unknown ()
    (.store false (.mk [] .ctype (.val (.ctype (intType []))))
      (.mk [] (.object .pointer) (.sym p.global.name))
      (.mk [] (.loaded .integer) (.val (.loaded (.specified (.integer value))))) .na))))))
  let body : Body := [18,17].foldr (fun value tail =>
    .mk [] (.sseq (.mk [] (.base (none,.unit))) (store value) tail)) suffix
  let file := {p.file with funs := p.file.funs.insert p.reader (.procedure loc marker rt args body)}
  have same : select file p.converter = select p.file p.converter := by unfold select; rfl
  return ⟨p.wire,file,p.converter,p.reader,p.global,same.trans p.selectedGlobal⟩

-- Synthetic two-store control: unrelated UIDs and nonmonotone aids. Swap
-- the right child's cached list to check that order is not inferred by rank.
#guard (do
  let c ← TypedBranch.decode typed
  let p ← insertStores c.projection
  let q ← TypedBranch.Prefixed.Chain.check p 2
  let ending := sampled (c.reader.body 2)
  let uids := [([0,0],41),([1,0,0],19),([0],6),([1],9),([1,0],7),([1,1],8)]
  let t : Tables := ⟨fun k => uids.lookup k, fun k => [(41,93),(19,12)].lookup k,
    fun k => [(6,[93]),(9,12 :: ending.ids),(7,[12]),(8,ending.ids)].lookup k⟩
  let out ← walk t ending q.body.spine []
  let bad := {t with children := fun k => if k == 9 then some (ending.ids ++ [12]) else t.children k}
  -- Synthetic full scope for the same two-store body, with no supplied cache.
  let relocated := (c.reader.body 2).sites.map (fun s => ([1,1] ++ s.path, s.id))
  let uid := fun path => some ((uids.lookup path).getD (10000 + path.foldl (fun n i => n * 16 + i) 1))
  let emits := [(41,93),(19,12)] ++ relocated.filterMap (fun (path,i) => (uid path).map (·,i))
  let noCache : Tables := ⟨uid, fun i => emits.lookup i, fun _ => none⟩
  let condition := fun path _ => if path == [1,1,0,0,1,1] then some true else none
  let computed ← walkDerivedCache noCache condition true 128 q.body.spine
  let root := q.body.spine.readerPath
  let source := q.body.spine.reader.source
  let inline ← TypedBranch.Continuation.Inline.reader uid true 128 root source
  let scope := noCache.scope inline.lookup condition
  let f ← ReaderFrame.split source
  let path := root ++ [1]
  let taint : TypedBranch.Taint.Scope := ⟨scope,fun _ => none,fun _ => none,fun _ => none⟩
  let empty : TypedBranch.Taint.Env := fun _ => none
  let expand : ReaderFrame.Expansions := fun _ _ _ => none
  let missing := noCache.scope (fun _ => none) condition
  let orderSave := (ReaderFrame.Local.checkPureSave scope 2 path f.save).isSome &&
    (ReaderFrame.Local.checkPureSave scope 1 path f.save).isNone &&
    (ReaderFrame.Local.checkPureSave missing 2 path f.save).isNone
  let taintSave := (ReaderFrame.checkUndefSave taint expand 3 path empty f.save).isSome &&
    (ReaderFrame.checkUndefSave taint expand 2 path empty f.save).isNone &&
    (ReaderFrame.checkUndefSave {taint with source := missing} expand 3 path empty f.save).isNone
  -- Measure the boundary on the independent suffix evaluator. With two
  -- stores, its minimum successful fuel must be shifted by exactly two.
  let n ← (List.range 129).find? (fun k => (TypedBranch.Continuation.eval scope k root source).isSome)
  let cache ← TypedBranch.Continuation.ActionCache.derive scope (n+2) [] q.source
  let tree ← TypedBranch.Continuation.Order.resolve scope n root source
  let suffix ← tree.replay cache.cache
  let tight ← walkDerivedCache noCache condition true (n+2) q.body.spine
  return orderSave && taintSave && (walkDerivedCache noCache condition true (n+1) q.body.spine).isNone &&
    suffix.po == ending.po && tight == out && computed == out && out.actions == [(93,true),(12,true)] ++ ending.actions &&
    out.po == [(93,5),(93,4),(93,3),(93,2),(93,12),(12,5),(12,4),(12,3),(12,2)] ++ ending.po &&
    (walk bad ending q.body.spine []).isNone) == some true
