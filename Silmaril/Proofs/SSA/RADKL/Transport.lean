module

public import Silmaril.SSA.RADKL.Defs

/-! Replay a branch under environment rewrites. In particular a pull need only
be monotone on coordinates actually present in the source memory. -/

@[expose] public section

namespace SSA.RADKL.Proofs

variable {n : ℕ} {V X : Type} {μ θ : Mem n V} {a b w : View n}
  {p : Code n V X} {r : X} {d e : Msg n V}

theorem unique (h : ValidMem μ) (hd : d ∈ μ) (he : e ∈ μ) (loc : d.loc = e.loc)
    (time : d.time = e.time) : d = e := by
  by_contra ne
  rcases h.apart d hd e he loc ne with le | le
  · exact (not_le_of_gt (h.segment e he)) (time ▸ le)
  · exact (not_le_of_gt (h.segment d hd)) (time.symm ▸ le)

theorem down_sup (ha : Down μ a) (hb : Down μ b) : Down μ (a ⊔ b) := by
  intro i
  rcases le_total (a i) (b i) with le | le
  · obtain ⟨m, hm, key, time, low⟩ := hb i
    exact ⟨m, hm, key, time.trans (max_eq_right le).symm, low.trans le_sup_right⟩
  · obtain ⟨m, hm, key, time, low⟩ := ha i
    exact ⟨m, hm, key, time.trans (max_eq_left le).symm, low.trans le_sup_left⟩

theorem down_mono (h : μ ⊆ θ) (ha : Down μ a) : Down θ a := by
  intro i
  obtain ⟨m, hit, data⟩ := ha i
  exact ⟨m, h hit, data⟩

theorem finish (h : Eval μ p a b r) (hm : ValidMem μ) (ha : Down μ a) :
    Down μ b ∧ a ≤ b := by
  induction h with
  | ret => exact ⟨ha, le_rfl⟩
  | ask m hit _ _ _ ih =>
    obtain ⟨down, le⟩ := ih (down_sup ha (hm.causal m hit))
    exact ⟨down, le_sup_left.trans le⟩

theorem extend (h : Eval μ p a b r) (more : μ ⊆ θ) : Eval θ p a b r := by
  induction h with
  | ret => exact .ret
  | ask m hit key can _ ih => exact .ask m (more hit) key can ih

structure Matches (f : View n → View n) (μ θ : Mem n V) : Prop where
  ordered : ∀ {a b}, Down μ a → Down μ b → ∀ i, a i ≤ b i → f a i ≤ f b i
  hit : ∀ m ∈ μ, ∃ l ∈ θ, l.loc = m.loc ∧ l.val = m.val ∧
    l.time = f m.view m.loc ∧ l.view ≤ f m.view

theorem transport {f} (h : Eval μ p a b r) (hm : ValidMem μ)
    (sim : Matches f μ θ) (ha : Down μ a) (start : w ≤ f a) :
    ∃ z, Eval θ p w z r ∧ z ≤ f b := by
  induction h generalizing w with
  | ret => exact ⟨_, .ret, start⟩
  | ask m hit key can _ ih =>
    obtain ⟨l, hl, key', eq, time, low⟩ := sim.hit m hit
    subst_vars
    have md := hm.causal m hit
    have both := down_sup ha md
    have before : w m.loc ≤ l.time :=
      (start _).trans ((sim.ordered ha md _ can).trans_eq time.symm)
    obtain ⟨z, run, bound⟩ := ih both (sup_le
      (start.trans (fun i => sim.ordered ha both i le_sup_left))
      (low.trans (fun i => sim.ordered md both i le_sup_right)))
    exact ⟨z, .ask l hl key' before (by rwa [eq]), bound⟩

theorem earlier (h : Eval μ p a b r) (hm : ValidMem μ) (ha : Down μ a)
    (start : w ≤ a) : ∃ z, Eval μ p w z r ∧ z ≤ b :=
  transport h hm (f := id) ⟨fun _ _ _ le => le,
    fun m hit => ⟨m, hit, rfl, rfl, rfl, le_rfl⟩⟩ ha start

theorem replaced (new : List (Msg n V)) (hd : d ∈ new) (key : d.loc = e.loc)
    (val : d.val = e.val) (time : d.time = e.time) (low : d.view ≤ e.view) :
    Matches id μ (replace e new μ) := by
  classical
  refine ⟨fun _ _ _ le => le, fun m hit => ?_⟩
  by_cases eq : m = e
  · subst m
    exact ⟨d, by simp [replace, hit, hd], key, val, time, low⟩
  · refine ⟨m, ?_, rfl, rfl, rfl, le_rfl⟩
    by_cases mem : e ∈ μ <;> simp [replace, mem, eq, hit]

private theorem kept {m : Msg n V} (hit : m ∈ μ) (ne : m ≠ e) :
    pulled e m ∈ condense e μ := by
  classical
  exact Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨ne, hit⟩, rfl⟩

private theorem moved {m : Msg n V} (key : m.loc = e.loc) (time : m.time = e.start) :
    (pulled e m).time = e.time := by
  change (if m.loc = e.loc ∧ m.time = e.start then e.time else m.time) = e.time
  exact ite_eq_left ⟨key, time⟩

-- The new interval covers the whole gap. A source endpoint strictly inside it
-- would survive pulling and contradict separation in the *target* memory.
private theorem gap (hs : ValidMem μ) (ht : ValidMem (condense e μ))
    {m l : Msg n V} (hm : m ∈ μ) (hl : l ∈ μ) (mk : m.loc = e.loc) (lk : l.loc = e.loc)
    (eq : m.time = e.start) (lt : e.start < l.time) : e.time ≤ l.time := by
  by_contra! bad
  have mne : m ≠ e := fun h => (ne_of_lt (eq.trans_lt (lt.trans bad))) (congrArg Msg.time h)
  have lne : l ≠ e := fun h => (ne_of_lt bad) (congrArg Msg.time h)
  have a := moved mk eq
  have b : (pulled e l).time = l.time := by
    change (if l.loc = e.loc ∧ l.time = e.start then e.time else l.time) = _
    exact ite_eq_right (fun h => (ne_of_gt lt) h.2)
  have ne : pulled e m ≠ pulled e l :=
    fun h => (ne_of_gt bad) (a.symm.trans ((congrArg Msg.time h).trans b))
  rcases ht.apart _ (kept hm mne) _ (kept hl lne) (mk.trans lk.symm) ne with u | u
  · exact (not_le_of_gt ((hs.segment l hl).trans bad)) (a ▸ u)
  · exact (not_le_of_gt ((hs.segment m hm).trans (eq.trans_lt lt))) (b ▸ u)

theorem condensed (h : Dovetail d e) (val : d.val = e.val) (present : e ∈ μ → d ∈ μ)
    (hs : ValidMem μ) (ht : ValidMem (condense e μ)) :
    Matches (pull e) μ (condense e μ) := by
  obtain ⟨key, time, le, _, lt⟩ := h
  have ordered : ∀ {a b}, Down μ a → Down μ b → ∀ i, a i ≤ b i → pull e a i ≤ pull e b i := by
    intro a b ha hb i cmp
    unfold pull
    split <;> split
    · exact le_rfl
    · rename_i move stay
      obtain ⟨m, hm, mk, mt, _⟩ := ha i
      obtain ⟨l, hl, lk, bt, _⟩ := hb i
      have less : e.start < b i := lt_of_le_of_ne (move.2 ▸ cmp)
        (fun eq => stay ⟨move.1, eq.symm⟩)
      exact (gap hs ht hm hl (mk.trans move.1) (lk.trans move.1)
        (mt.trans move.2) (less.trans_eq bt.symm)).trans_eq bt
    · rename_i _ move
      exact (cmp.trans_eq move.2).trans lt.le
    · exact cmp
  refine ⟨ordered, fun m hit => ?_⟩
  by_cases eq : m = e
  · subst m
    have hd := present hit
    have ne : d ≠ e := fun eq => (ne_of_lt (time.trans_lt lt)) (congrArg Msg.time eq)
    refine ⟨pulled e d, kept hd ne, key, val, ?_,
      fun i => ordered (hs.causal d hd) (hs.causal e hit) i (le i)⟩
    rw [moved key time]
    change e.time = if e.loc = e.loc ∧ e.time = e.start then e.time else e.time
    simp
  · exact ⟨pulled e m, kept hit eq, rfl, rfl, rfl, le_rfl⟩

end SSA.RADKL.Proofs
