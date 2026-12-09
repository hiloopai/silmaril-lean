module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Projection.Defs
public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer

open Preexec (Edges Edge)
open Preexec.ActionMap

private theorem innerMem (ys : List Nat) (a : Nat) (es : Edges) {e : Edge}
    (h : e ∈ ys.foldl (fun out b => (a,b)::out) es) : e ∈ es ∨ e.1 = a ∧ e.2 ∈ ys := by
  induction ys generalizing es with
  | nil => exact Or.inl h
  | cons b bs ih =>
    rcases ih ((a,b)::es) h with h | ⟨ha,hb⟩
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact Or.inl h
    · exact Or.inr ⟨ha,List.mem_cons_of_mem _ hb⟩

private theorem outerMem (xs ys : List Nat) (es : Edges) {e : Edge}
    (h : e ∈ xs.foldl (fun out a => ys.foldl (fun out b => (a,b)::out) out) es) :
    e ∈ es ∨ e.1 ∈ xs ∧ e.2 ∈ ys := by
  induction xs generalizing es with
  | nil => exact Or.inl h
  | cons a xs ih =>
    rcases ih _ h with h | ⟨ha,hb⟩
    · rcases innerMem ys a es h with h | ⟨ha,hb⟩
      · exact Or.inl h
      · exact Or.inr ⟨by simp [ha],hb⟩
    · exact Or.inr ⟨List.mem_cons_of_mem _ ha,hb⟩

private def tag (a b : Nat → Int) (e : Edge) : Row × Row := (⟨e.1,a e.1⟩,⟨e.2,b e.2⟩)

private theorem resolveTagged (m : Table) (es : Edges) (a b : Nat → Int)
    (h : ∀ e ∈ es, m e.1 = some ⟨e.1,a e.1⟩ ∧ m e.2 = some ⟨e.2,b e.2⟩) :
    resolve m es = some (es.map (tag a b)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hl,hr⟩ := h e (by simp)
    simp only [resolve, Option.bind_eq_bind, Option.pure_def] at ih
    simp [resolve, List.mapM_cons, Option.bind_eq_bind, hl,hr,tag,
      ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))]

private theorem resolveCat (m : Table) (xs ys : Edges) (as bs : List (Row × Row))
    (ha : resolve m xs = some as) (hb : resolve m ys = some bs) :
    resolve m (xs ++ ys) = some (as ++ bs) := by
  simp [resolve, List.mapM_append, Option.bind_eq_bind] at ha hb ⊢
  simp [ha,hb]

private theorem taggedFilter (es : Edges) (a b : Nat → Int) (test : Int → Int → Bool) :
    ((es.map (tag a b)).filter fun (l,r) => test l.tid r.tid).map ids =
      es.filter (fun e => test (a e.1) (b e.2)) := by
  induction es with
  | nil => simp
  | cons e es ih => cases ht : test (a e.1) (b e.2) <;> simp [tag, ids, ht, ih]

/-- Partition the actual `do_file` input from the admitted role assignment,
then obtain `po` by resolving the three raw segments through the final map. -/
theorem projectReaderProof (m : Table) (parents : Parents) (globalIds : List Nat)
    (globalProd : Edges) (r : Output) (initialTid readerTid : Int) (globalTid : Nat → Int) (d : Deps)
    (separate : readerTid ≠ initialTid)
    (globalEnds : ∀ e ∈ globalProd, e.1 ∈ globalIds ∧ e.2 ∈ globalIds)
    (readerEnds : ∀ e ∈ r.po, e.1 ∈ r.ids ∧ e.2 ∈ r.ids)
    (globals : ∀ i ∈ globalIds, m i = some ⟨i,globalTid i⟩)
    (reader : ∀ i ∈ r.ids, m i = some ⟨i,readerTid⟩)
    (depTotal : ∀ a b, (a,b) ∈ d.addr ++ d.data ++ d.ctrl → (m a).isSome ∧ (m b).isSome) :
    let g := globalIds.map (fun i => (⟨i,globalTid i⟩ : Row))
    let input := readerInput g globalProd r readerTid d
    ∃ o, Preexec.ActionMap.project m parents initialTid input.actions input.prod input.deps = some o ∧
      o.initial = g.filter (·.tid == initialTid) ∧
      o.ordinary = g.filter (·.tid != initialTid) ++ r.ids.map (⟨·,readerTid⟩) ∧
      o.po = ((cartesian globalIds r.ids).filter fun e => globalTid e.1 == readerTid) ++
        (globalProd.filter fun e => globalTid e.1 == globalTid e.2) ++ r.po := by
  let cross := cartesian globalIds r.ids
  let fn := fun _ : Nat => readerTid
  have hc : resolve m cross = some (cross.map (tag globalTid fn)) := by
    apply resolveTagged
    intro e he
    rcases outerMem globalIds r.ids [] he with h | ⟨ha,hb⟩
    · simp at h
    · exact ⟨globals _ ha,reader _ hb⟩
  have hg := resolveTagged m globalProd globalTid globalTid (fun e h =>
    ⟨globals _ (globalEnds e h).1,globals _ (globalEnds e h).2⟩)
  have hr := resolveTagged m r.po fn fn (fun e h =>
    ⟨reader _ (readerEnds e h).1,reader _ (readerEnds e h).2⟩)
  have hp := resolveCat m (cross ++ globalProd) r.po _ _ (resolveCat m _ _ _ _ hc hg) hr
  obtain ⟨addr,ha⟩ := (resolve_total m d.addr).mpr fun _ _ h => depTotal _ _ (by simp [h])
  obtain ⟨data,hd⟩ := (resolve_total m d.data).mpr fun _ _ h => depTotal _ _ (by simp [h])
  obtain ⟨ctrl,ht⟩ := (resolve_total m d.ctrl).mpr fun _ _ h => depTotal _ _ (by simp [h])
  have po : ((((cross.map (tag globalTid fn) ++ globalProd.map (tag globalTid globalTid)) ++
      r.po.map (tag fn fn)).filter fun (l,r) => l.tid == r.tid).map ids) =
      (cross.filter fun e => globalTid e.1 == readerTid) ++
        (globalProd.filter fun e => globalTid e.1 == globalTid e.2) ++ r.po := by
    simp [List.filter_append, List.map_append, taggedFilter, fn]
  have gIds : ((globalIds.map fun i => (⟨i,globalTid i⟩ : Row)).map Row.id) = globalIds := by
    simp [List.map_map, Function.comp_def]
  simp only [readerInput, gIds]
  change ∃ o, Preexec.ActionMap.project m parents initialTid _
    (cross ++ globalProd ++ r.po) d = some o ∧ _
  unfold Preexec.ActionMap.project
  simp only [hp,ha,hd,ht, Option.bind_eq_bind, Option.bind_some, Option.pure_def, po, Option.some.injEq]
  refine ⟨_,rfl,?_,?_,rfl⟩
  · simp [List.filter_map, Function.comp_def, separate]
  · have h : (readerTid != initialTid) = true := by simpa using separate
    simp [List.filter_map, Function.comp_def, h]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer
