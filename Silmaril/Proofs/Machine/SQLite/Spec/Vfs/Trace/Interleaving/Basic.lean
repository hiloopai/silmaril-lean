module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Defs
import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Thms

/-! # Proofs: projections, bundles and the interleaving fiber -/

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Interleaving

variable {N N' N'' : Type}

/-! ## Event renaming -/

/-- Renaming depends only on the value of the map at the event's own name. -/
theorem mapName_congr {f g : N → N'} (e : Event N) (h : f e.vfsName = g e.vfsName) :
    e.mapName f = e.mapName g := by
  obtain ⟨o, r⟩ := e
  cases o <;>
    (simp only [Event.vfsName, Op.vfsName] at h
     simp only [Event.mapName, Op.mapName, Op.respMapName]; rw [h])

theorem mapName_eq_self_of_vfsName (f : N → N) (e : Event N) (h : f e.vfsName = e.vfsName) :
    e.mapName f = e := by
  obtain ⟨o, r⟩ := e
  cases o <;>
    (simp only [Event.vfsName, Op.vfsName] at h
     simp only [Event.mapName, Op.mapName, Op.respMapName]; rw [h])

theorem strip_mapName (f : N → N') (e : Event N) : strip (Event.mapName f e) = strip e := by
  simp only [strip, ← Event.mapName_comp]

theorem vfsName_tag (n : N) (e : Event Unit) : (tag n e).vfsName = n := by
  simp [tag]

theorem strip_tag (n : N) (e : Event Unit) : strip (tag n e) = e := by
  simp only [strip, tag, ← Event.mapName_comp]
  exact mapName_eq_self_of_vfsName _ e rfl

theorem tag_strip {n : N} {e : Event N} (h : e.vfsName = n) : tag n (strip e) = e := by
  simp only [strip, tag, ← Event.mapName_comp]
  exact mapName_eq_self_of_vfsName _ e (by simp [h])

/-- At a fixed name, `strip` is injective. -/
theorem eq_of_strip_eq {n : N} {e e' : Event N} (h : e.vfsName = n) (h' : e'.vfsName = n)
    (hs : strip e = strip e') : e = e' := by
  rw [← tag_strip h, ← tag_strip h', hs]

/-! ## Projections -/

section Project

variable [DecidableEq N]

@[simp] theorem project_nil (n : N) : project n ([] : Trace N) = [] := rfl

theorem project_cons (n : N) (e : Event N) (t : Trace N) :
    project n (e :: t) = if e.vfsName = n then strip e :: project n t else project n t := by
  by_cases h : e.vfsName = n <;> simp [project, h]

theorem project_append (n : N) (t u : Trace N) :
    project n (t ++ u) = project n t ++ project n u := by
  simp [project, List.filter_append]

theorem project_eq_nil_iff (n : N) (t : Trace N) :
    project n t = [] ↔ ∀ e ∈ t, e.vfsName ≠ n := by
  simp [project, List.filter_eq_nil_iff]

theorem project_vfsName_ne_nil {e : Event N} {t : Trace N} (he : e ∈ t) :
    project e.vfsName t ≠ [] := by
  rw [ne_eq, project_eq_nil_iff]
  intro h
  exact h e he rfl

theorem bundle_nil : bundle ([] : Trace N) = Bundle.empty := rfl

theorem bundle_append (t u : Trace N) :
    bundle (t ++ u) = Bundle.append (bundle t) (bundle u) := by
  funext n
  exact project_append n t u

theorem bundle_cons (e : Event N) (t : Trace N) :
    bundle (e :: t) = Bundle.cons e (bundle t) := by
  funext m
  by_cases h : e.vfsName = m
  · subst h
    simp [bundle, Bundle.cons, project_cons]
  · simp [bundle, Bundle.cons, project_cons, h, Function.update_of_ne (Ne.symm h)]

theorem project_map_tag (n m : N) (l : Local) :
    project m (l.map (tag n)) = if n = m then l else [] := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, project_cons, ih, vfsName_tag, strip_tag]
    by_cases h : n = m <;> simp [h]

/-! ## Support -/

theorem support_bundle_subset (t : Trace N) :
    Bundle.support (bundle t) ⊆ {n | n ∈ t.map Event.vfsName} := by
  intro n hn
  simp only [Bundle.support, Set.mem_ofPred_eq, bundle, ne_eq, project_eq_nil_iff] at hn
  push Not at hn
  obtain ⟨e, he, rfl⟩ := hn
  exact List.mem_map_of_mem he

theorem support_bundle_finite (t : Trace N) : (Bundle.support (bundle t)).Finite :=
  (List.finite_toSet (t.map Event.vfsName)).subset (support_bundle_subset t)

theorem project_sequential (names : List N) (hn : names.Nodup) (b : Bundle N) (m : N) :
    project m (sequential names b) = if m ∈ names then b m else [] := by
  induction names with
  | nil => simp [sequential]
  | cons n ns ih =>
    rw [List.nodup_cons] at hn
    simp only [sequential, List.flatMap_cons, project_append, project_map_tag] at ih ⊢
    rw [ih hn.2]
    by_cases h : n = m
    · subst h
      simp [hn.1]
    · simp [h, Ne.symm h]

theorem bundle_sequential (names : List N) (hn : names.Nodup) (b : Bundle N)
    (hcover : ∀ n, b n ≠ [] → n ∈ names) : bundle (sequential names b) = b := by
  funext m
  change project m (sequential names b) = b m
  rw [project_sequential names hn]
  by_cases h : m ∈ names
  · simp [h]
  · simp only [h, ite_false]
    by_contra hne
    exact h (hcover m (Ne.symm hne))

theorem realizable_iff_support_finite (b : Bundle N) :
    Realizable b ↔ (Bundle.support b).Finite := by
  constructor
  · rintro ⟨t, rfl⟩
    exact support_bundle_finite t
  · intro hfin
    refine ⟨sequential hfin.toFinset.toList b, bundle_sequential _ (Finset.nodup_toList _) b ?_⟩
    intro n hn
    simpa [Bundle.support] using hn

theorem bundle_not_surjective [Infinite N] : ¬ Function.Surjective (bundle (N := N)) := by
  intro hs
  let e : Event Unit := ⟨.fileSize () "", Except.ok 0⟩
  have hreal : Realizable (fun _ : N => [e]) := hs _
  rw [realizable_iff_support_finite] at hreal
  have huniv : Bundle.support (fun _ : N => [e]) = Set.univ := by
    ext n
    simp [Bundle.support]
  rw [huniv] at hreal
  exact Set.infinite_univ hreal

/-! ## The fiber -/

theorem nil_mem_interleavings_iff (b : Bundle N) :
    ([] : Trace N) ∈ interleavings b ↔ b = Bundle.empty := by
  simp only [interleavings, Set.mem_ofPred_eq, bundle_nil]
  exact eq_comm

theorem cons_mem_interleavings_iff (e : Event N) (t : Trace N) (b : Bundle N) :
    e :: t ∈ interleavings b ↔
      (b e.vfsName).head? = some (strip e) ∧ t ∈ interleavings (Bundle.pop e.vfsName b) := by
  simp only [interleavings, Set.mem_ofPred_eq, bundle_cons]
  constructor
  · rintro rfl
    refine ⟨by simp [Bundle.cons], ?_⟩
    funext m
    by_cases h : m = e.vfsName
    · subst h
      simp [Bundle.pop, Bundle.cons]
    · simp [Bundle.pop, Bundle.cons, Function.update_of_ne h]
  · rintro ⟨hhead, ht⟩
    rw [ht]
    funext m
    by_cases h : m = e.vfsName
    · subst h
      obtain ⟨x, rest, hb⟩ : ∃ x rest, b e.vfsName = x :: rest := by
        cases hbn : b e.vfsName with
        | nil => simp [hbn] at hhead
        | cons x rest => exact ⟨x, rest, rfl⟩
      rw [hb] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp [Bundle.pop, Bundle.cons, hb]
    · simp [Bundle.pop, Bundle.cons, Function.update_of_ne h]

/-! ## Bundles forget only interleaving -/

/-- Locate the first event of name `n`. -/
theorem split_of_project_eq_cons (n : N) {u : Trace N} {x : Event Unit} {rest : Local}
    (h : project n u = x :: rest) :
    ∃ u₁ e u₂, u = u₁ ++ e :: u₂ ∧ project n u₁ = [] ∧ e.vfsName = n ∧ strip e = x ∧
      project n u₂ = rest := by
  induction u with
  | nil => simp at h
  | cons a u ih =>
    rw [project_cons] at h
    by_cases ha : a.vfsName = n
    · simp only [ha, ite_true, List.cons.injEq] at h
      exact ⟨[], a, u, rfl, rfl, ha, h.1, h.2⟩
    · simp only [ha, ite_false] at h
      obtain ⟨u₁, e, u₂, rfl, h₁, he, hx, hr⟩ := ih h
      refine ⟨a :: u₁, e, u₂, rfl, ?_, he, hx, hr⟩
      simp [project_cons, ha, h₁]

theorem perm_of_bundle_eq {t u : Trace N} (h : bundle t = bundle u) : t.Perm u := by
  induction t generalizing u with
  | nil =>
    cases u with
    | nil => exact List.Perm.refl _
    | cons a u =>
      exfalso
      have := congrFun h a.vfsName
      simp [bundle, project_cons] at this
  | cons e t ih =>
    have hn := congrFun h e.vfsName
    simp only [bundle, project_cons, ite_true] at hn
    obtain ⟨u₁, e', u₂, rfl, h₁, he', hx, hr⟩ := split_of_project_eq_cons e.vfsName hn.symm
    have hee : e' = e := eq_of_strip_eq he' rfl hx
    subst hee
    have ht : bundle t = bundle (u₁ ++ u₂) := by
      funext m
      have hm := congrFun h m
      simp only [bundle, project_append, project_cons] at hm ⊢
      by_cases hm' : e'.vfsName = m
      · subst hm'
        simp only [ite_true, h₁, List.nil_append, List.cons.injEq] at hm
        rw [hm.2, h₁, List.nil_append]
      · simpa [hm'] using hm
    exact ((ih ht).cons e').trans List.perm_middle.symm

theorem bundle_eq_bundle_iff (t u : Trace N) :
    bundle t = bundle u ↔ t.Perm u ∧ ∀ n, project n t = project n u :=
  ⟨fun h => ⟨perm_of_bundle_eq h, congrFun h⟩, fun h => funext h.2⟩

end Project

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving
