module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Alignment.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Fuel.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer

open Core CoreAdapter Continuation ActionCache Preexec

variable {p loc marker ci source raw budget rows}

private theorem leftEval (t : Tables) (inline : Nat → Option Body) (condition : Path → TypedProfile.Pure → Option Bool)
    (n : Nat) (path : Path) (body : Body) (global : Sym) (z : Int) (e : Eval)
    (checked : storeValue global body = some z) (he : eval (t.scope inline condition) n (child path 0) body = some e) :
    ∃ i, t.leaf (path ++ [0,0]) = some i ∧ e = ⟨[(i,true)],false⟩ := by
  unfold storeValue at checked
  split at checked
  · rcases n with _ | _ | n
    · simp [eval] at he
    · simp [eval] at he
    · have same : (t.scope inline condition).leaf (child (child path 0) 0) = t.leaf (path ++ [0,0]) := by
        simp [Tables.scope, Scope.leaf, Tables.leaf, child, List.append_assoc]
      simp only [eval, same, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨i, hi, eq⟩ := he
      exact ⟨i,hi,(Option.some.inj eq).symm⟩
  · contradiction

private abbrev VisitValues (s : Scope) (cache : Table) (vs : List Visit) : Prop :=
  ∀ v ∈ vs, ∃ i out, s.uid v.path = some i ∧ eval s v.fuel v.path v.body = some out ∧
    cache.cache i = some (out.actions.map Prod.fst)

/-- Reconcile each prefix sequence with the actual child visits; in
particular these reads are not guessed from the final order. -/
private theorem prefixProof (c : Spine p loc marker ci source raw budget rows) (t : Tables)
    (inline : Nat → Option Body) (condition : Path → TypedProfile.Pure → Option Bool)
    (n : Nat) (path : Path) (vs : List Visit) (cache : Table) (ending : Eval) (po : Edges)
    (hv : visits (t.scope inline condition) (n+c.stores.length) path source = some vs)
    (vals : VisitValues (t.scope inline condition) cache vs)
    (he : eval (t.scope inline condition) n (path ++ c.readerPath) c.reader.source = some ending) :
    ∃ out, walk {t with children := cache.cache} ⟨ending.actions,po⟩ c path = some out ∧
      eval (t.scope inline condition) (n+c.stores.length) path source = some ⟨out.actions,ending.drop⟩ := by
  induction c generalizing path vs with
  | ending e =>
    exact ⟨⟨ending.actions,po⟩,rfl,by simpa [Spine.stores, Spine.readerPath, Spine.reader, e.source_eq] using he⟩
  | @store lhs rhs _ _ _ _ ann pat z _ checked _ _ _ _ _ _ tail ih =>
    simp only [Spine.stores, List.length_cons, List.length_map, Nat.add_succ] at hv ⊢
    obtain ⟨ls,rs,hl,hr,rfl⟩ := visits_strong (t.scope inline condition) _ path ann pat lhs rhs vs hv
    have hrSub : rs ⊆ ls ++ rs ++ [⟨n+tail.stores.length+1,path,.mk ann (.sseq pat lhs rhs)⟩] :=
      fun _ h => by simp [h]
    have hlSub : ls ⊆ ls ++ rs ++ [⟨n+tail.stores.length+1,path,.mk ann (.sseq pat lhs rhs)⟩] :=
      fun _ h => by simp [h]
    obtain ⟨o, ho, eo⟩ := ih (child path 1) rs hr (fun v h => vals v (hrSub h)) (by
      simpa only [Spine.reader, Spine.readerPath, child, List.append_assoc, List.cons_append, List.nil_append] using he)
    obtain ⟨lu, le, hlu, hle, cl⟩ := vals _ (hlSub (visits_root hl))
    obtain ⟨ru, re, hru, hre, cr⟩ := vals _ (hrSub (visits_root hr))
    obtain ⟨i, fi, rfl⟩ := leftEval t inline condition _ path lhs p.global.name z le checked hle
    have reEq := Option.some.inj (hre.symm.trans eo)
    subst re
    have lcache : ({t with children := cache.cache} : Tables).ids (path ++ [0]) = some [i] := by
      have u : t.uid (path ++ [0]) = some lu := hlu
      simp [Tables.ids, u, cl]
    have rcache : ({t with children := cache.cache} : Tables).ids (path ++ [1]) = some o.ids := by
      have u : t.uid (path ++ [1]) = some ru := hru
      simp [Tables.ids, u, cr, Output.ids]
    refine ⟨⟨(i,true) :: o.actions, cartesian [i] o.ids ++ o.po⟩, ?_, ?_⟩
    · rw [walk]
      change (do
        let j ← t.leaf (path ++ [0,0])
        let rest ← walk {t with children := cache.cache} ⟨ending.actions,po⟩ tail (child path 1)
        let l ← ({t with children := cache.cache} : Tables).ids (path ++ [0])
        let r ← ({t with children := cache.cache} : Tables).ids (path ++ [1])
        if l = [j] ∧ r = rest.ids then some (⟨(j,true) :: rest.actions,cartesian l r ++ rest.po⟩ : Output) else none) = _
      simp [fi, ho, lcache, rcache]
    · rw [eval]
      simp [hle, eo, Eval.seq, Eval.guard]

theorem completeProof (c : Spine p loc marker ci source raw budget rows) (t : Tables)
    (condition : Path → TypedProfile.Pure → Option Bool) (limit : Bool) (n : Nat)
    (entries : Inline.Entries) (cache : Table) (ending : Eval) (tree : Order.Tree)
    (hi : Inline.reader t.uid limit (n+c.stores.length) c.readerPath c.reader.source = some entries)
    (hc : derive (t.scope entries.lookup condition) (n+c.stores.length) [] source = some cache)
    (he : eval (t.scope entries.lookup condition) n c.readerPath c.reader.source = some ending)
    (ht : Order.resolve (t.scope entries.lookup condition) n c.readerPath c.reader.source = some tree)
    (unique : ∀ full, eval (t.scope entries.lookup condition) (n+c.stores.length) [] source = some full →
      (full.actions.map Prod.fst).Nodup) :
    ∃ out ids, walkDerivedCache t condition limit (n+c.stores.length) c = some out ∧
      eval (t.scope entries.lookup condition) (n+c.stores.length) [] source = some ⟨out.actions,ending.drop⟩ ∧
      storeIds t c [] = some ids ∧ out.actions = ids.map (·, true) ++ ending.actions ∧
      out.po = prefixPo ids tree.plan.ids ++ tree.plan.po := by
  let s := t.scope entries.lookup condition
  obtain ⟨vs,hv,vals⟩ := derived_visits s _ [] source cache hc
  obtain ⟨out,hw,hfull⟩ := prefixProof c t entries.lookup condition n [] vs cache ending tree.plan.po hv vals
    (by simpa only [List.nil_append] using he)
  obtain ⟨ids,hm,ha,hp⟩ := walk_exact {t with children := cache.cache} ⟨ending.actions,tree.plan.po⟩ out c [] hw
  have nd : out.ids.Nodup := unique _ hfull
  obtain ⟨_,_,a⟩ := align s n _ _ ending tree he ht
  have ns : tree.plan.ids.Nodup := by
    rw [← a.ids]
    apply (List.sublist_append_right _ _).nodup
    simpa only [Output.ids, ha, List.map_append] using nd
  have rep := (c.replay_reader s n [] vs cache ending tree hv hc
    (by simpa only [List.nil_append] using he) (by simpa only [List.nil_append] using ht) ns).2
  have eFull := eval_of_le s _ _ (Nat.le_add_right n c.stores.length) ending he
  have tFull := Order.resolve_of_le s _ _ (Nat.le_add_right n c.stores.length) tree ht
  refine ⟨out,ids,?_,hfull,hm,ha,?_⟩
  · rw [walkDerivedCache_eq t condition limit _ c entries cache hi hc]
    exact (walkComputedSuffix_iff {t with children := cache.cache} entries.lookup condition _ c
      tree tree.plan ending out tFull rep eFull).mpr ⟨a.ids,hw,nd⟩
  · simpa only [Output.ids, a.ids] using hp

private theorem leftOrder (s : Scope) (n : Nat) (path : Path) (body : Body) (global : Sym) (z : Int)
    (t : Order.Tree) (check : storeValue global body = some z)
    (h : Order.resolve s n (child path 0) body = some t) :
    ∃ id, s.leaf (path ++ [0,0]) = some id ∧ t = .leaf id true := by
  unfold storeValue at check
  split at check
  · rcases n with _ | _ | n
    · simp [Order.resolve] at h
    · simp [Order.resolve] at h
    · simp only [Order.resolve,child,List.append_assoc,List.cons_append,List.nil_append,
        Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨id,hi,eq⟩ := h
      exact ⟨id,hi,(Option.some.inj eq).symm⟩
  · contradiction

theorem traversalFoldProof (c : Spine p loc marker ci source raw budget rows) (t : Tables)
    (inl : Nat → Option Body) (cond : Path → TypedProfile.Pure → Option Bool)
    (n : Nat) (p₀ : Path) (e : Eval) (ord : Order.Tree)
    (he : eval (t.scope inl cond) (n+c.stores.length) p₀ source = some e)
    (ht : Order.resolve (t.scope inl cond) (n+c.stores.length) p₀ source = some ord) :
    ∃ (suffix : Eval) (tree : Order.Tree) (ids : List ActionId),
      eval (t.scope inl cond) n (p₀ ++ c.readerPath) c.reader.source = some suffix ∧
      Order.resolve (t.scope inl cond) n (p₀ ++ c.readerPath) c.reader.source = some tree ∧
      storeIds t c p₀ = some ids ∧ e = ⟨ids.map (·,true) ++ suffix.actions,suffix.drop⟩ ∧
      ord.plan.ids = ids ++ tree.plan.ids ∧ ord.plan.po = prefixPo ids tree.plan.ids ++ tree.plan.po := by
  induction c generalizing p₀ e ord with
  | ending r =>
    refine ⟨e,ord,[],?_,?_,rfl,rfl,rfl,rfl⟩
    · simpa [Spine.stores,Spine.reader,Spine.readerPath,r.source_eq] using he
    · simpa [Spine.stores,Spine.reader,Spine.readerPath,r.source_eq] using ht
  | @store lhs rhs _ _ _ _ ann pat val _ checked _ _ _ _ _ _ tail ih =>
    simp only [Spine.stores,List.length_cons,List.length_map,Nat.add_succ,eval,Order.resolve,
      Option.bind_eq_bind,Option.bind_eq_some_iff] at he ht
    obtain ⟨l,hl,r,hr,eq⟩ := he
    obtain ⟨tl,htl,tr,htr,k,_,j,_,oeq⟩ := ht
    obtain ⟨id,leaf,rfl⟩ := leftEval t inl cond _ p₀ lhs p.global.name val l checked hl
    obtain ⟨id',leaf',rfl⟩ := leftOrder _ _ _ _ _ _ tl checked htl
    have idEq : id = id' := Option.some.inj (leaf.symm.trans leaf')
    subst id'
    obtain ⟨e',o',ids,es,os,ss,rs,ri,rp⟩ := ih _ _ _ hr htr
    cases Option.some.inj eq
    cases Option.some.inj oeq
    refine ⟨e',o',id::ids,?_,?_,?_,?_,?_,?_⟩
    · simpa [Spine.readerPath,Spine.reader,child,List.append_assoc] using es
    · simpa [Spine.readerPath,Spine.reader,child,List.append_assoc] using os
    · have htail : tail.stores.mapM (fun x => t.leaf (p₀ ++ 1 :: x.1)) = some ids := by
        simpa [storeIds,child,List.append_assoc] using ss
      simp [storeIds,Spine.stores,List.mapM_cons,leaf,List.mapM_map,Function.comp_def,htail]
    · simp [rs,Eval.seq,Eval.guard]
    · simp [Order.Tree.plan,ri]
    · simp [Order.Tree.plan,ri,rp,prefixPo,fan,List.append_assoc]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer
