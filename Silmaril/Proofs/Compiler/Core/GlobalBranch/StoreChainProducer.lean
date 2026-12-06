module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer

open CoreAdapter Preexec

variable {p loc marker ci source raw budget rows}

theorem exactProof (t : Tables) (ending out : Output)
    (spine : Spine p loc marker ci source raw budget rows) (path : Path)
    (h : walk t ending spine path = some out) :
    ∃ ids, storeIds t spine path = some ids ∧
      out.actions = ids.map (·, true) ++ ending.actions ∧
      out.po = prefixPo ids ending.ids ++ ending.po := by
  induction spine generalizing path out with
  | ending _ =>
    change some ending = some out at h
    cases Option.some.inj h
    exact ⟨[], rfl, rfl, rfl⟩
  | store _ _ _ _ _ _ _ _ _ _ _ tail ih =>
    rw [walk] at h
    obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨lids, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rids, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i links
      obtain ⟨rfl, rfl⟩ := links
      have eo := Option.some.inj h
      subst out
      obtain ⟨ids, hm, ha, hp⟩ := ih r (path ++ [1]) hr
      have hids : r.ids = ids ++ ending.ids := by
        simp [Output.ids, ha, Function.comp_def]
      refine ⟨i :: ids, ?_, by simp [ha], ?_⟩
      · have hm' : (tail.stores.mapM fun s => t.leaf (path ++ 1 :: s.1)) = some ids := by
          simpa only [storeIds, List.append_assoc, List.cons_append, List.nil_append] using hm
        simp [storeIds, Spine.stores, List.mapM_cons, List.mapM_map, Function.comp_def, hi, hm']
      · simp [prefixPo, fan, hids, hp, List.append_assoc]
    · contradiction

theorem inventoryProof (t : Tables) (ending out : Output)
    (spine : Spine p loc marker ci source raw budget rows)
    (h : walk t ending spine [] = some out)
    (hs : (ReaderRows spine.reader).mapM (fun r => t.leaf (spine.readerPath ++ r.1)) = some ending.ids) :
    rows.mapM (fun r => t.leaf r.1) = some out.ids := by
  obtain ⟨ids, hm, ha, _⟩ := exactProof t ending out spine [] h
  simp only [storeIds, List.nil_append] at hm
  simp [spine.inventory, List.mapM_append, List.mapM_map, Function.comp_def, hm, hs, Output.ids, ha]

theorem fanProof (i : ActionId) (xs : List ActionId) : fan i xs = (xs.map (i, ·)).reverse := by
  have fold (ys : List ActionId) (acc : Edges) :
      ys.foldl (fun out y => (i,y) :: out) acc = (ys.map (i, ·)).reverse ++ acc := by
    induction ys generalizing acc with
    | nil => rfl
    | cons y ys ih => simp [ih, List.append_assoc]
  simp [fan, cartesian]

theorem prefixPoProof (i j : ActionId) (ids suffix : List ActionId) :
    (i,j) ∈ prefixPo ids suffix ↔
      ∃ before after, ids = before ++ i :: after ∧ j ∈ after ++ suffix := by
  induction ids with
  | nil => simp [prefixPo]
  | cons k ids ih =>
    simp only [prefixPo, List.mem_append, fanProof, List.mem_reverse, List.mem_map, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨x,hx,rfl,rfl⟩ | ⟨before,after,h,hm⟩)
      · exact ⟨[],ids,rfl,hx⟩
      · exact ⟨k :: before, after, congrArg (k :: ·) h, hm⟩
    · rintro ⟨before, after, h, hm⟩
      cases before with
      | nil =>
        cases h
        exact Or.inl ⟨j,hm,rfl,rfl⟩
      | cons b before => exact Or.inr ⟨before,after,(List.cons.inj h).2,hm⟩

theorem prefixFilterProof (ids suffix : List ActionId) (threadOf : ActionId → ThreadId) (tid : ThreadId)
    (h : ∀ i ∈ ids ++ suffix, threadOf i = tid) :
    (prefixPo ids suffix).filter (fun (i,j) => threadOf i == threadOf j) = prefixPo ids suffix := by
  apply List.filter_eq_self.mpr
  intro e he
  obtain ⟨before, after, hi, hj⟩ := (prefixPoProof e.1 e.2 ids suffix).mp he
  have hl : e.1 ∈ ids ++ suffix := by simp [hi]
  have hr : e.2 ∈ ids ++ suffix := by
    rw [hi, List.append_assoc]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
  simp [h _ hl, h _ hr]

theorem computedSuffixProof (t : Tables)
    (inline : Nat → Option Body) (condition : Path → TypedProfile.Pure → Option Bool)
    (fuel : Nat) (spine : Spine p loc marker ci source raw budget rows)
    (tree : Continuation.Order.Tree) (order : Continuation.Order.Plan) (ending : Continuation.Eval) (out : Output)
    (ht : Continuation.Order.resolve (t.scope inline condition) fuel spine.readerPath spine.reader.source = some tree)
    (hr : tree.replay t.children = some order)
    (he : Continuation.eval (t.scope inline condition) fuel spine.readerPath spine.reader.source = some ending) :
    walkComputedSuffix t inline condition fuel spine = some out ↔
      ending.actions.map Prod.fst = order.ids ∧
        walk t ⟨ending.actions,order.po⟩ spine [] = some out ∧ out.ids.Nodup := by
  by_cases h : ending.actions.map Prod.fst = order.ids
  · cases hw : walk t ⟨ending.actions,order.po⟩ spine [] with
    | none => simp [walkComputedSuffix, ht, hr, he, h, hw]
    | some a =>
      by_cases nd : a.ids.Nodup
      · simp [walkComputedSuffix, ht, hr, he, h, hw, nd]
        exact fun eq => eq ▸ nd
      · simp [walkComputedSuffix, ht, hr, he, h, hw, nd]
        exact fun eq hn => nd (eq.symm ▸ hn)
  · simp [walkComputedSuffix, ht, hr, he, h]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer
