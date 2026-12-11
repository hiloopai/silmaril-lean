module

public import Silmaril.Logic.Lem.Scheduling.Defs
public import Mathlib.Logic.Relation
import Silmaril.Proofs.Logic.Lem.Scheduling.Priority

public section
namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Proofs
open Surface (File)
open Relation (TransGen)

variable {seen : List String} {xs ys : List File} {f : File} {x : String} {reg : Registry}

theorem schedule_ordered (h : Schedule seen xs ys) : xs.Perm ys ∧ Ordered seen ys := by
  induction h with
  | nil => exact ⟨.refl _, .nil⟩
  | cons h hn hf _ ih =>
    exact ⟨(next_perm h).trans (ih.1.cons _), .cons hn hf (next_deps h) ih.2⟩

theorem schedule_unique {zs} (h : Schedule seen xs ys) (k : Schedule seen xs zs) : ys = zs := by
  induction h generalizing zs with
  | nil => cases k with
    | nil => rfl
    | cons h => cases h
  | cons h hn _ _ ih => cases k with
    | nil => cases h
    | cons g gm _ tail =>
      obtain ⟨rfl, rfl⟩ := pull_unique h g
      cases Option.some.inj (hn.symm.trans gm)
      exact congrArg (List.cons _) (ih tail)

theorem schedule_self (h : Ordered seen xs) : Schedule seen xs xs := by
  induction h with
  | nil => exact .nil
  | cons n f d _ ih => exact .cons (Pull.here d) n f ih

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

private theorem peel {rest : List File} (c : Closed seen xs) (h : Acyclic xs)
    (perm : xs.Perm (f :: rest)) (ok : dependencies f ⊆ seen) :
    ∃ name, moduleName f = some name ∧ name ∉ seen ∧ Closed (name :: seen) rest ∧
      Acyclic rest ∧ rest.length < xs.length := by
  have valid := closed_perm c perm
  obtain ⟨name, hn⟩ : ∃ name, moduleName f = some name := by
    cases eq : moduleName f with
    | none => exact (valid.named (by simp [eq])).elim
    | some name => exact ⟨_, rfl⟩
  obtain ⟨fresh, closed⟩ := (closed_cons hn ok).mp valid
  have sub : rest ⊆ xs := fun _ hm => perm.mem_iff.mpr (List.mem_cons_of_mem _ hm)
  have smaller : rest.length < xs.length := by rw [perm.length_eq]; exact Nat.lt_succ_self _
  exact ⟨name, hn, fresh, closed, acyclic_subset h sub, smaller⟩

private theorem order_exists {seen xs} (c : Closed seen xs) (h : Acyclic xs) :
    ∃ order, xs.Perm order ∧ Ordered seen order := by
  by_cases ne : xs = []
  · subst xs; exact ⟨[], .refl [], .nil⟩
  obtain ⟨f, hf, least⟩ := minimal h xs ne
  have ok : dependencies f ⊆ seen := by
    intro x hx
    rcases c.supplied f hf x hx with ready | dep
    · exact ready
    · obtain ⟨g, hg, eq⟩ := List.mem_map.mp dep
      exact (least g hg (.single ⟨hg, hf, x, eq, hx⟩)).elim
  obtain ⟨pre, post, eq⟩ := List.append_of_mem hf
  have perm : xs.Perm (f :: (pre ++ post)) := eq.symm ▸ List.perm_middle
  obtain ⟨_, hn, fresh, closed, acyclic, smaller⟩ := peel c h perm ok
  obtain ⟨_, p, o⟩ := order_exists closed acyclic
  exact ⟨_, perm.trans (p.cons _), .cons hn fresh ok o⟩
termination_by xs.length

theorem progress (c : Closed seen xs) (h : Acyclic xs) (ne : xs ≠ []) :
    ∃ f rest, Next seen xs f rest := by
  obtain ⟨_, perm, order⟩ := order_exists c h
  exact next_of_order order perm c.distinct ne

theorem schedule_exists {seen xs} (c : Closed seen xs) (h : Acyclic xs) : ∃ order, Schedule seen xs order := by
  by_cases ne : xs = []
  · subst xs; exact ⟨[], .nil⟩
  obtain ⟨f, rest, hf⟩ := progress c h ne
  obtain ⟨_, hn, fresh, closed, acyclic, smaller⟩ := peel c h (next_perm hf) (next_deps hf)
  obtain ⟨_, ho⟩ := schedule_exists closed acyclic
  exact ⟨_, .cons hf hn fresh ho⟩
termination_by xs.length

theorem permutation_iff : (∃ order, xs.Perm order ∧ Ordered seen order) ↔ Closed seen xs ∧ Acyclic xs := by
  constructor
  · rintro ⟨order, perm, ho⟩
    obtain ⟨c, a⟩ := ordered_closed ho
    exact ⟨closed_perm c perm.symm, acyclic_subset a (fun _ h => perm.mem_iff.mp h)⟩
  · exact fun ⟨c, a⟩ => order_exists c a

end Silmaril.Logic.Lem.Elaboration.Scheduling.Proofs
