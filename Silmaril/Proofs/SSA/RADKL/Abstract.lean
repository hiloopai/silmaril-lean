module

public import Silmaril.SSA.RADKL.Abstract.Defs
import Silmaril.Proofs.SSA.RADKL.Trace

/-! Abstract rewrites cannot end at a passive trace. Closure therefore
preserves and reflects inclusion of read-only concrete denotations. -/

@[expose] public section

namespace SSA.RADKL.Proofs

variable {n : ℕ} {V X : Type} {a w : View n} {xs : List (Mem n V)}
  {p q : Code n V X} {t u : Trace n V} {r : X}

private theorem diagonal_valid (h : Valid a xs w) : (diagonal a xs w).Valid := by
  refine ⟨?_, List.pairwise_map.mpr h.grows, ?_, ?_, h.order, ?_⟩
  · intro s hit
    obtain ⟨μ, mem, rfl⟩ := List.mem_map.mp hit
    exact ⟨h.mem μ mem, h.mem μ mem, le_rfl⟩
  · intro s hit
    obtain ⟨μ, mem, rfl⟩ := List.mem_map.mp hit
    exact h.first μ mem
  · obtain ⟨μ, hit, down⟩ := h.last
    exact ⟨_, List.mem_map.mpr ⟨μ, hit, rfl⟩, down⟩
  · intro s hit m hm no
    obtain ⟨μ, _, rfl⟩ := List.mem_map.mp hit
    exact (no hm).elim

theorem abstract_valid (h : Abstract p t r) : t.Valid := by
  cases h with
  | seed h => exact diagonal_valid (valid_den h)
  | step _ _ ok => exact ok

private theorem passive : ¬ (diagonal a xs w).Active := by
  rintro ⟨s, hit, m, hm, no⟩
  obtain ⟨μ, _, rfl⟩ := List.mem_map.mp hit
  exact no hm

private theorem before {s : Site n V} {ms} (v : (s.fill ms).Valid)
    (fresh : ∀ m ∈ ms, m ∉ s.before) : s.before ⊆ s.rest := by
  classical
  have mem : (s.before, ms.toFinset ∪ s.rest) ∈ (s.fill ms).steps := by simp [Site.fill]
  intro m hit
  rcases Finset.mem_union.mp ((v.mem _ mem).2.2 hit) with h | h
  · exact (fresh m (List.mem_toFinset.mp h) hit).elim
  · exact h

private theorem publication {s : Site n V} {ms} {m : Msg n V}
    (hit : m ∈ ms) (new : m ∉ s.before) : (s.fill ms).Active := by
  classical
  exact ⟨(s.before, ms.toFinset ∪ s.rest), by simp [Site.fill],
    m, Finset.mem_union_left _ (List.mem_toFinset.mpr hit), new⟩

theorem step_active (step : AbstractStep t u) (v : t.Valid) : u.Active := by
  cases step with
  | tighten s d e _ fe new _ _ _ _ _ =>
    exact publication (m := e) (by simp) (fun h => fe.1 (before v (by simpa) h))
  | absorb s d e _ _ fm nd ne _ =>
    exact publication (m := {e with start := d.start}) (by simp)
      (fun h => fm.1 (before v (by simp [nd, ne]) h))
  | dilute s d e _ _ new _ _ => exact publication (by simp) new

theorem diagonal_iff : Abstract p (diagonal a xs w) r ↔ denote p a xs w r := by
  refine ⟨?_, Abstract.seed⟩
  generalize eq : diagonal a xs w = t
  intro tr
  cases tr with
  | seed h =>
    have left := congrArg Trace.first eq
    have right := congrArg Trace.last eq
    have mids := congrArg (fun t => t.steps.map Prod.fst) eq
    simp [diagonal, Function.comp_def] at left right mids
    rwa [left, right, mids]
  | step prev rw _ =>
    exact (passive (eq ▸ step_active rw (abstract_valid prev))).elim

theorem abstract_iff_concrete : Refines p q ↔ Included p q := by
  constructor
  · exact fun ref _ _ _ _ tr => diagonal_iff.mp (ref _ _ (.seed tr))
  · intro inc t r tr
    induction tr with
    | seed h => exact .seed (inc _ _ _ _ h)
    | step _ rw ok ih => exact .step ih rw ok

end SSA.RADKL.Proofs
