module

public import Silmaril.SSA.RARelease.Sequence.Defs

/-! The segment conditions of DKL Fig. 5 preserve causality and minimality.
This proves that requiring a valid target memory imposes no extra restriction. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Proofs

open RADKL
variable {n : ℕ} {V X : Type} {μ ρ : Mem n V} {a b : View n} {d m : Msg n V}

theorem mem_extend : d ∈ extend μ m ↔ d = m ∨ d ∈ μ := by
  classical exact Finset.mem_insert

theorem subset_extend : μ ⊆ extend μ m := fun _ h => mem_extend.mpr (.inr h)
theorem in_extend : m ∈ extend μ m := mem_extend.mpr (.inl rfl)

theorem down_more (h : μ ⊆ ρ) (d : Down μ a) : Down ρ a := by
  intro i
  obtain ⟨e, hit, data⟩ := d i
  exact ⟨e, h hit, data⟩

theorem uniq (h : ValidMem μ) (hd : d ∈ μ) (hm : m ∈ μ)
    (loc : d.loc = m.loc) (time : d.time = m.time) : d = m := by
  by_contra ne
  rcases h.apart _ hd _ hm loc ne with low | high
  · exact (not_le_of_gt (h.segment _ hm)) (time ▸ low)
  · exact (not_le_of_gt (h.segment _ hd)) (time.symm ▸ high)

theorem update_le (lt : a m.loc < m.time) (upd : m.view = Function.update a m.loc m.time) :
    a ≤ m.view := by
  intro i
  by_cases same : i = m.loc
  · subst i; exact lt.le
  · rw [upd, Function.update_of_ne same]

theorem publish (valid : ValidMem μ) (down : Down μ a) (seg : m.start < m.time)
    (lt : a m.loc < m.time) (upd : m.view = Function.update a m.loc m.time)
    (gap : ∀ d ∈ μ, d.loc = m.loc → d.time ≤ m.start ∨ m.time ≤ d.start) : Publishes μ a m := by
  have vacant (d : Msg n V) (hit : d ∈ μ) (eq : d.loc = m.loc) : d.time ≠ m.time := by
    rcases gap d hit eq with low | high
    · exact (low.trans_lt seg).ne
    · exact (high.trans_lt (valid.segment _ hit)).ne'
  have new : m ∉ μ := fun h => vacant m h rfl rfl
  have causal : Down (extend μ m) m.view := by
    intro i
    by_cases same : i = m.loc
    · subst i; exact ⟨m, in_extend, rfl, rfl, le_rfl⟩
    · obtain ⟨d, hit, loc, t, low⟩ := down i
      exact ⟨d, subset_extend hit, loc, by rw [upd, Function.update_of_ne same, t],
        low.trans (update_le lt upd)⟩
  have target {e f} (edge : Edge (extend μ m) e f) : f ∈ μ := by
    rcases mem_extend.mp edge.2.1 with same | hit
    · subst f
      have he := (mem_extend.mp edge.1).resolve_left edge.2.2.1
      obtain ⟨d, hd, eq, t, _⟩ := valid.causal e he m.loc
      exact (vacant d hd eq (t.trans edge.2.2.2)).elim
    · exact hit
  have path {e f} (h : Relation.TransGen (Edge (extend μ m)) e f) :
      f ∈ μ ∧ (e ∈ μ → Relation.TransGen (Edge μ) e f) := by
    induction h with
    | single s => exact ⟨target s, fun he => .single ⟨he, target s, s.2.2⟩⟩
    | tail _ s ih => exact ⟨target s, fun he => .tail (ih.2 he) ⟨ih.1, target s, s.2.2⟩⟩
  refine ⟨new, lt, upd, ⟨⟨m, in_extend⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro d hit
    rcases mem_extend.mp hit with rfl | h
    · exact seg
    · exact valid.segment _ h
  · intro d hd e he key ne
    rcases mem_extend.mp hd with rfl | hd₀ <;> rcases mem_extend.mp he with rfl | he₀
    · exact (ne rfl).elim
    · exact (gap _ he₀ key.symm).symm
    · exact gap _ hd₀ key
    · exact valid.apart _ hd₀ _ he₀ key ne
  · intro d h
    rcases mem_extend.mp h with rfl | hit
    · exact causal
    · exact down_more subset_extend (valid.causal _ hit)
  · intro e cycle d h key
    obtain ⟨he, lift⟩ := path cycle
    rcases mem_extend.mp h with same | hit
    · subst d
      obtain ⟨f, hf, loc, time, _⟩ := down m.loc
      exact (valid.minimal e (lift he) f hf (loc.trans key)).trans (time.le.trans lt.le)
    · exact valid.minimal e (lift he) d hit key

theorem publishes_iff (hm : ValidMem μ) (ha : Down μ a) :
    Publishes μ a m ↔ m.start < m.time ∧ a m.loc < m.time ∧
      m.view = Function.update a m.loc m.time ∧
      ∀ d ∈ μ, d.loc = m.loc → d.time ≤ m.start ∨ m.time ≤ d.start := by
  constructor
  · intro w
    exact ⟨w.valid.segment _ in_extend, w.advance, w.update, fun d hit loc =>
      w.valid.apart _ (subset_extend hit) _ in_extend loc (fun eq => w.new (eq ▸ hit))⟩
  · rintro ⟨seg, lt, upd, gap⟩
    exact publish hm ha seg lt upd gap

theorem read_info {i v} (rd : Eval μ (.load i) a b v) (hm : ValidMem μ) (ha : Down μ a) :
    Down μ b ∧ a ≤ b := by
  have ok := ((trace_iff (xs := [])).mp (sound rd hm ha)).1
  exact ⟨by simpa using ok.last, ok.order⟩

theorem growth {p : Prog n V X} {x} (r : Run p μ a ρ b x) : μ ⊆ ρ := by
  induction r with
  | ret => exact le_rfl
  | get _ _ ih => exact ih
  | put _ _ _ ih => exact subset_extend.trans ih

end SSA.RARelease.Sequence.Proofs
