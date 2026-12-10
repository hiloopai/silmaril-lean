module

public import Silmaril.Logic.Lem.Scheduling.Defs
public import Mathlib.Logic.Relation

public section
namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Proofs
open Surface (File)
open Relation (TransGen)

variable {seen : List String} {xs ys : List File} {f : File} {x : String} {reg : Registry}

theorem lookup_none : reg.lookup x = none ↔ x ∉ reg.map Prod.fst := by
  rw [List.lookup_eq_none_iff]; simp only [List.mem_map, bne_iff_ne]; grind only

theorem ready : Ready reg f ↔ dependencies f ⊆ reg.map Prod.fst := by
  simp only [Ready, Option.isSome_iff_ne_none, ne_eq, lookup_none, Classical.not_not]
  rfl

theorem first_perm (h : First seen xs f ys) : xs.Perm (f :: ys) := by
  induction h with
  | here => exact .refl _
  | skip _ _ ih => exact (ih.cons _).trans (.swap ..)

theorem first_deps (h : First seen xs f ys) : dependencies f ⊆ seen := by
  induction h <;> assumption

theorem first_unique {g zs} (h : First seen xs f ys) (h' : First seen xs g zs) :
    f = g ∧ ys = zs := by
  induction h generalizing g zs <;> cases h' <;> grind only

theorem pick_of_first (h : First (reg.map Prod.fst) xs f ys) :
    ∃ p, pick reg xs = some p ∧ p.file = f ∧ p.rest = ys := by
  induction h with
  | here h => simp [pick, ready.mpr h]
  | skip hn _ ih =>
    obtain ⟨p, hp, eq, er⟩ := ih
    simp [pick, mt ready.mp hn, hp, eq, er]

theorem first_of_pick {p : Pick reg xs} (h : pick reg xs = some p) :
    First (reg.map Prod.fst) xs p.file p.rest := by
  induction xs with
  | nil => cases h
  | cons f fs ih =>
    by_cases hr : Ready reg f
    · simp [pick, hr] at h; subst p
      exact .here (ready.mp hr)
    · cases eq : pick reg fs with
      | none => simp [pick, hr, eq] at h
      | some q =>
        simp [pick, hr, eq] at h; subst p
        exact .skip (mt ready.mpr hr) (ih eq)

theorem schedule_ordered (h : Schedule seen xs ys) : xs.Perm ys ∧ Ordered seen ys := by
  induction h with
  | nil => exact ⟨.refl _, .nil⟩
  | cons h hn hf _ ih =>
    exact ⟨(first_perm h).trans (ih.1.cons _), .cons hn hf (first_deps h) ih.2⟩

theorem schedule_unique {zs} (h : Schedule seen xs ys) (k : Schedule seen xs zs) : ys = zs := by
  induction h generalizing zs with
  | nil => cases k with
    | nil => rfl
    | cons h => cases h
  | cons h hn _ _ ih => cases k with
    | nil => cases h
    | cons g gm _ tail =>
      obtain ⟨rfl, rfl⟩ := first_unique h g
      cases Option.some.inj (hn.symm.trans gm)
      exact congrArg (List.cons _) (ih tail)

theorem schedule_self (h : Ordered seen xs) : Schedule seen xs xs := by
  induction h with
  | nil => exact .nil
  | cons n f d _ ih => exact .cons (.here d) n f ih

theorem closed_perm (h : Closed seen xs) (p : xs.Perm ys) : Closed seen ys := by
  have pm := p.map moduleName
  constructor
  · simpa only [← pm.mem_iff] using h.named
  · exact pm.nodup_iff.mp h.distinct
  · simpa only [← pm.mem_iff] using h.fresh
  · simpa only [← p.mem_iff, ← pm.mem_iff] using h.supplied

theorem acyclic_subset (h : Acyclic xs) (s : ys ⊆ xs) : Acyclic ys := by
  intro f hf
  exact h f (TransGen.mono (fun _ _ e => ⟨s e.1, s e.2.1, e.2.2⟩) _ _ hf)

theorem closed_cons (hn : moduleName f = some x) (hd : dependencies f ⊆ seen) :
    Closed seen (f :: xs) ↔ x ∉ seen ∧ Closed (x :: seen) xs := by
  constructor
  · rintro ⟨n, d, a, c⟩
    simp only [List.map_cons, hn, List.nodup_cons, List.mem_cons, Option.some.injEq] at n d a c
    refine ⟨?_, ⟨?_, d.2, ?_, ?_⟩⟩ <;> grind only [List.mem_cons]
  · rintro ⟨e, n, d, a, c⟩
    change ∀ ⦃z⦄, z ∈ dependencies f → z ∈ seen at hd
    constructor <;>
      simp only [List.map_cons, hn, List.nodup_cons, List.mem_cons, Option.some.injEq] <;>
      grind only [List.mem_cons]

private theorem no_cycle_cons (h : Acyclic xs) (early : ∀ g, ¬ Edge (f :: xs) g f) :
    Acyclic (f :: xs) := by
  have avoid {a b} (e : Edge (f :: xs) a b) : b ≠ f := fun eq => early a (eq ▸ e)
  have cut {a b} (p : TransGen (Edge (f :: xs)) a b) :
      b ≠ f ∧ (a ≠ f → TransGen (Edge xs) a b) := by
    induction p with
    | single e =>
      have ne := avoid e
      refine ⟨ne, fun ha => .single ?_⟩
      exact ⟨(List.mem_cons.mp e.1).resolve_left ha, (List.mem_cons.mp e.2.1).resolve_left ne, e.2.2⟩
    | tail _ e ih =>
      have ne := avoid e
      refine ⟨ne, fun ha => (ih.2 ha).tail ?_⟩
      exact ⟨(List.mem_cons.mp e.1).resolve_left ih.1, (List.mem_cons.mp e.2.1).resolve_left ne, e.2.2⟩
  intro a path
  obtain ⟨ne, sub⟩ := cut path
  exact h a (sub ne)

theorem ordered_closed (h : Ordered seen xs) : Closed seen xs ∧ Acyclic xs := by
  induction h with
  | nil =>
    refine ⟨⟨by simp, by simp, by simp, by simp⟩, fun _ p => ?_⟩
    cases p <;> simp_all [Edge]
  | cons hn hf hd _ ih =>
    have c := (closed_cons hn hd).mpr ⟨hf, ih.1⟩
    refine ⟨c, no_cycle_cons ih.2 ?_⟩
    rintro g ⟨hg, _, y, ny, hy⟩
    exact c.fresh y (hd y hy) (List.mem_map.mpr ⟨g, hg, ny⟩)

private theorem minimal (h : Acyclic xs) (ys : List File) (ne : ys ≠ []) :
    ∃ f ∈ ys, ∀ g ∈ ys, ¬TransGen (Edge xs) g f := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    by_cases empty : ys = []
    · subst ys; exact ⟨y, by simp, by simpa using h y⟩
    obtain ⟨z, hz, least⟩ := ih empty
    by_cases hy : TransGen (Edge xs) y z
    · refine ⟨y, by simp, ?_⟩
      simp only [List.forall_mem_cons]
      exact ⟨h y, fun g hg e => least g hg (e.trans hy)⟩
    · exact ⟨z, List.mem_cons_of_mem _ hz, List.forall_mem_cons.mpr ⟨hy, least⟩⟩

private theorem first_exists (h : ∃ f ∈ xs, dependencies f ⊆ seen) :
    ∃ f rest, First seen xs f rest := by
  induction xs with
  | nil => simp at h
  | cons f fs ih =>
    by_cases hr : dependencies f ⊆ seen
    · exact ⟨_, _, .here hr⟩
    obtain ⟨g, hg, deps⟩ := h
    have gm : g ∈ fs := (List.mem_cons.mp hg).resolve_left (fun eq => hr (eq ▸ deps))
    obtain ⟨a, rest, ha⟩ := ih ⟨g, gm, deps⟩
    exact ⟨_, _, .skip hr ha⟩

theorem progress (c : Closed seen xs) (h : Acyclic xs) (ne : xs ≠ []) :
    ∃ f rest, First seen xs f rest := by
  obtain ⟨f, hf, least⟩ := minimal h xs ne
  apply first_exists
  refine ⟨f, hf, fun x hx => ?_⟩
  rcases c.supplied f hf x hx with ready | dep
  · exact ready
  · obtain ⟨g, hg, eq⟩ := List.mem_map.mp dep
    exact (least g hg (.single ⟨hg, hf, x, eq, hx⟩)).elim

theorem schedule_exists {seen xs} (c : Closed seen xs) (h : Acyclic xs) : ∃ order, Schedule seen xs order := by
  by_cases ne : xs = []
  · subst xs; exact ⟨[], .nil⟩
  obtain ⟨f, rest, hf⟩ := progress c h ne
  have perm := first_perm hf
  have valid := closed_perm c perm
  obtain ⟨name, hn⟩ : ∃ name, moduleName f = some name := by
    cases eq : moduleName f with
    | none => exact (valid.named (by simp [eq])).elim
    | some name => exact ⟨_, rfl⟩
  obtain ⟨fresh, closed⟩ := (closed_cons hn (first_deps hf)).mp valid
  have sub : rest ⊆ xs := fun _ hm => perm.mem_iff.mpr (List.mem_cons_of_mem _ hm)
  have smaller : rest.length < xs.length := by rw [perm.length_eq]; exact Nat.lt_succ_self _
  obtain ⟨order, ho⟩ := schedule_exists closed (acyclic_subset h sub)
  exact ⟨_, .cons hf hn fresh ho⟩
termination_by xs.length

theorem permutation_iff : (∃ order, xs.Perm order ∧ Ordered seen order) ↔ Closed seen xs ∧ Acyclic xs := by
  constructor
  · rintro ⟨order, perm, ho⟩
    obtain ⟨c, a⟩ := ordered_closed ho
    exact ⟨closed_perm c perm.symm, acyclic_subset a (fun _ h => perm.mem_iff.mp h)⟩
  · rintro ⟨c, a⟩
    obtain ⟨order, ho⟩ := schedule_exists c a
    exact ⟨order, schedule_ordered ho⟩

end Silmaril.Logic.Lem.Elaboration.Scheduling.Proofs
