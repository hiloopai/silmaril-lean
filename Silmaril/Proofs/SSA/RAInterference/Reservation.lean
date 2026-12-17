module

public import Silmaril.Proofs.SSA.RAInterference.Replay

/-! Reserve the lower half of each local segment and respect the cut before its publication. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

variable {γ S F T : Mem n V} {A : View n}

def reserved (m : Msg n V) (A : View n) : Msg n V :=
  ⟨m.loc, m.val, m.start, Function.update A m.loc (middle m)⟩

theorem reserved_time : (reserved m A).time = middle m := by simp [reserved, Msg.time]

theorem reserve_decodes (v : ValidMem γ) (hit : m ∈ γ)
    (dec : Decodes γ A a) (wr : Publishes μ a m) : Decodes γ (reserved m A).view m.view := by
  intro i
  by_cases eq : i = m.loc
  · subst i
    have h := halves (v.segment m hit)
    rw [show (reserved m A).view m.loc = middle m from reserved_time]
    exact ⟨m, hit, rfl, h.1, h.2.le, rfl⟩
  · rw [wr.update, Function.update_of_ne eq]
    simpa [reserved, eq] using dec i

theorem reserve (v : ValidMem γ) (sub : μ ⊆ γ) (hit : m ∈ γ)
    (dec : Decodes γ A a) (wr : Publishes μ a m) (valid : ValidMem T) (down : Down T A)
    (all : ∀ d ∈ T, Upper γ d ∨ Lower γ μ d) : Publishes T A (reserved m A) := by
  have h := halves (v.segment m hit)
  have prec : A m.loc < middle m := by
    obtain ⟨d, hd, loc, _, le, eq⟩ := dec m.loc
    have lt := eq.trans_lt wr.advance
    rcases v.apart d hd m hit loc (fun u => lt.ne (congrArg Msg.time u)) with lo | hi
    · exact (le.trans lo).trans_lt h.1
    · exact (lt.not_ge (hi.trans (v.segment _ hd).le)).elim
  apply (publishes_iff valid down).mpr
  rw [reserved_time]
  refine ⟨h.1, prec, rfl, fun d hd loc => ?_⟩
  rcases all d hd with ⟨_, e, he, key, _, lo, hi, _⟩ | ⟨e, he, key, _, lo, hi, _⟩
  · by_cases same : e = m
    · subst e; exact .inr lo.ge
    rw [lo, hi]
    rcases v.apart e he m hit (key.symm.trans loc) same with low | high
    · exact .inl low
    · exact .inr (h.2.le.trans (high.trans (halves (v.segment _ he)).1.le))
  · rw [lo, hi]
    rcases v.apart e (sub he) m hit (key.symm.trans loc) (fun eq => wr.new (eq ▸ he)) with low | high
    · exact .inl ((halves (v.segment _ (sub he))).2.le.trans low)
    · exact .inr (h.2.le.trans high)

theorem available (v : ValidMem γ) (hit : m ∈ γ) (dec : Decodes γ (reserved m A).view m.view)
    (h : Shadows μ S a) (future : Future (extend S (shadow m m.view)) F m.view)
    (old : ∀ e ∈ T, e ∉ F → Lower γ μ e) (hd : d ∈ T)
    (before : d.time ≤ (reserved m A).view d.loc) : Upper μ d ∨ Lower γ μ d := by
  by_cases mem : d ∈ F
  · have used : d ∈ extend S (shadow m m.view) := by
      by_contra no
      exact (future.late d mem no).not_ge (before.trans (dec.low _))
    rcases mem_add.mp used with rfl | held
    · have bad : m.time ≤ (reserved m A).time := before
      rw [reserved_time] at bad
      exact ((halves (v.segment _ hit)).2.not_ge bad).elim
    · exact .inl (h.copies d held)
  · exact .inr (old d hd mem)

theorem select_read (v : ValidMem μ) (valid : ValidMem γ) (sub : μ ⊆ γ)
    (h : Shadows μ S (a ⊔ m.view)) (dec : Decodes γ A a)
    (hit : m ∈ μ) (can : a m.loc ≤ m.time) :
    ∃ d ∈ S, d.loc = m.loc ∧ d.val = m.val ∧ A m.loc ≤ d.time ∧
      Decodes γ (A ⊔ d.view) (a ⊔ m.view) := by
  obtain ⟨d, hd, key, tm, low⟩ := h.down m.loc
  have time := tm.trans (max_eq_right can)
  obtain ⟨down, e, he, loc, val, _, eq, high⟩ := h.copies d hd
  have same := unique v he hit (loc.symm.trans key) (eq.symm.trans time)
  subst e
  have both := dec.join valid (self_decode valid (more sub down))
  have views : a ⊔ d.view = a ⊔ m.view := le_antisymm (sup_le le_sup_left low) (sup_le_sup_left high _)
  exact ⟨d, hd, key, val, ((dec.low _).trans can).trans_eq time.symm, views ▸ both⟩

end SSA.RAInterference.Proofs
