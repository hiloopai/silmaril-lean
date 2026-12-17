module

public import Silmaril.Proofs.SSA.RAInterference.Placement
import Mathlib.Data.Finset.Max

/-! Recover the pre-release view even when several actions were merged by Mumble. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

theorem strict (v : ValidMem ρ) (sub : μ ⊆ ρ) (down : Down μ a)
    (hit : m ∈ ρ) (new : m ∉ μ) (le : a ≤ m.view) : a m.loc < m.time := by
  obtain ⟨d, hd, key, time, _⟩ := down m.loc
  exact lt_of_le_of_ne (le _) fun eq => new (unique v (sub hd) hit key (time.trans eq) ▸ hd)

-- A dependency on a later local release would give a non-minimal cycle.
theorem previous (v : ValidMem ρ) (sub : μ ⊆ ρ) (down : Down μ a)
    (hit : m ∈ ρ) (new : m ∉ μ) (le : a ≤ m.view)
    (later : ∀ d ∈ ρ, d ∉ extend μ m → m.view ≤ d.view)
    {i : Fin n} (other : i ≠ m.loc) :
    ∃ d ∈ μ, d.loc = i ∧ d.time = m.view i ∧ d.view ≤ m.view := by
  obtain ⟨d, hd, key, time, low⟩ := v.causal m hit i
  refine ⟨d, ?_, key, time, low⟩
  by_contra no
  have ne : d ≠ m := fun eq => other (key.symm.trans (congrArg Msg.loc eq))
  have eq := le_antisymm low (later d hd (fun h => (mem_add.mp h).elim ne no))
  have f : Edge ρ m d := ⟨hit, hd, ne.symm, by rw [key, time]⟩
  have g : Edge ρ d m := ⟨hd, hit, ne, congrFun eq _⟩
  obtain ⟨l, hl, lk, lt, _⟩ := down m.loc
  have small := v.minimal m (.tail (.single f) g) l (sub hl) lk
  exact (strict v sub down hit new le).not_ge (small.trans_eq lt)

theorem predecessor (u : ValidMem μ) (v : ValidMem ρ) (sub : μ ⊆ ρ) (down : Down μ a)
    (hit : m ∈ ρ) (new : m ∉ μ) (le : a ≤ m.view)
    (later : ∀ d ∈ ρ, d ∉ extend μ m → m.view ≤ d.view) :
    ∃ c, Down μ c ∧ a ≤ c ∧ Publishes μ c m := by
  classical
  let S := μ.filter (fun z => z.loc = m.loc ∧ z.view ≤ m.view)
  obtain ⟨d, hd, key, time, low⟩ := down m.loc
  have ds : d ∈ S := Finset.mem_filter.mpr ⟨hd, key, low.trans le⟩
  obtain ⟨l, hl, top⟩ := Finset.exists_max_image S Msg.time ⟨d, ds⟩
  obtain ⟨mem, loc, vle⟩ := Finset.mem_filter.mp hl
  let c := Function.update m.view m.loc l.time
  have maxview (z : Msg n V) (hz : z ∈ μ) (zle : z.view ≤ m.view) : z.view ≤ c := by
    intro i
    by_cases eq : i = m.loc
    · subst i
      obtain ⟨f, hf, fk, ft, fl⟩ := u.causal z hz m.loc
      simpa [c, ← ft] using top f (Finset.mem_filter.mpr ⟨hf, fk, fl.trans zle⟩)
    · simpa [c, eq] using zle i
  have hc : Down μ c := by
    intro i
    by_cases eq : i = m.loc
    · subst i; exact ⟨l, mem, loc, by simp [c], maxview l mem vle⟩
    · obtain ⟨f, hf, fk, ft, fl⟩ := previous v sub down hit new le later eq
      exact ⟨f, hf, fk, by simpa [c, eq] using ft, maxview f hf fl⟩
  have cl : c ≤ m.view := by
    intro i
    by_cases eq : i = m.loc
    · subst i; simpa [c, Msg.time, loc] using vle m.loc
    · simp [c, eq]
  refine ⟨c, hc, ?_, (publishes_iff u hc).mpr ⟨v.segment _ hit, strict v sub hc hit new cl,
    by simp [c, Msg.time], fun f hf fk => v.apart _ (sub hf) _ hit fk (fun eq => new (eq ▸ hf))⟩⟩
  intro i
  by_cases eq : i = m.loc
  · subst i; simpa [c, ← time] using top d ds
  · simpa [c, eq] using le i

end SSA.RAInterference.Proofs
