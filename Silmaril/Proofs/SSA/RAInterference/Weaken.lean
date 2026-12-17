module

public import Silmaril.Proofs.SSA.RAInterference.Tightening

/-! Weakening a local publication preserves compatible histories in the entire suffix. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

theorem Raises.eq (r : Raises d e) (h : e.view ≤ d.view) : d = e := by
  obtain ⟨key, val, start, _, le⟩ := r
  have views := le_antisymm le h
  cases d; cases e; cases key; cases val; cases start; cases views; rfl

theorem Raises.down (r : Raises d e) (ha : Down (extend μ e) a) : Down (extend μ d) a := by
  intro i
  obtain ⟨z, hz, key, time, le⟩ := ha i
  rcases mem_add.mp hz with rfl | hit
  · exact ⟨d, new_mem, r.loc.trans key, r.time.trans time, r.le.trans le⟩
  · exact ⟨z, old_mem hit, key, time, le⟩

private theorem edge_le (v : ValidMem μ) (edge : Edge μ d e) : e.view ≤ d.view := by
  obtain ⟨z, hz, key, tm, low⟩ := v.causal d edge.1 e.loc
  exact unique v hz edge.2.1 key (tm.trans edge.2.2.2) ▸ low

theorem Raises.weaken (r : Raises d e) (v : ValidMem (extend μ e))
    (ne : e ∉ μ) (hd : Down (extend μ d) d.view) : ValidMem (extend μ d) := by
  by_cases eq : d = e
  · subst d; exact v
  have nd : d ∉ μ := fun h => eq (unique v (old_mem h) new_mem r.loc r.time)
  have seg : ∀ z ∈ extend μ d, z.start < z.time := by
    intro z hz
    rcases mem_add.mp hz with rfl | hit
    · rw [r.start, r.time]; exact v.segment _ new_mem
    · exact v.segment _ (old_mem hit)
  have apart : ∀ z ∈ extend μ d, ∀ l ∈ extend μ d, z.loc = l.loc → z ≠ l →
      z.time ≤ l.start ∨ l.time ≤ z.start := by
    intro z hz l hl key diff
    rcases mem_add.mp hz with same | hit <;> rcases mem_add.mp hl with same' | hit'
    · exact (diff (same.trans same'.symm)).elim
    · subst z
      rw [r.start, r.time]
      exact v.apart _ new_mem _ (old_mem hit') (r.loc.symm.trans key) (fun g => ne (g ▸ hit'))
    · subst l
      rw [r.start, r.time]
      exact v.apart _ (old_mem hit) _ new_mem (key.trans r.loc) (fun g => ne (g ▸ hit))
    · exact v.apart _ (old_mem hit) _ (old_mem hit') key diff
  have down : ∀ z ∈ extend μ d, Down (extend μ d) z.view := by
    intro z hz
    rcases mem_add.mp hz with rfl | h
    · exact hd
    · exact r.down (v.causal _ (old_mem h))
  -- Every edge decreases the view weakly. An edge into d decreases
  -- strictly, since it used to point to e. Thus d cannot be on a cycle.
  have edge {z l} (h : Edge (extend μ d) z l) :
      l.view ≤ z.view ∧ (z.view ≤ l.view → l ∈ μ) := by
    obtain ⟨hz, hl, diff, tm⟩ := h
    rcases mem_add.mp hl with same | hit
    · subst l
      have old := (mem_add.mp hz).resolve_left diff
      have prev : Edge (extend μ e) z e := ⟨old_mem old, new_mem, fun g => ne (g ▸ old),
        (congrArg z.view r.loc.symm).trans (tm.trans r.time)⟩
      have le := edge_le v prev
      exact ⟨r.le.trans le, fun u => (eq (r.eq (le.trans u))).elim⟩
    · obtain ⟨f, hf, loc, time, le⟩ := down z hz l.loc
      have eq : f = l := by
        by_contra no
        rcases apart f hf l hl loc no with low | high
        · exact (seg l hl).not_ge ((time.trans tm) ▸ low)
        · exact (seg f hf).not_ge ((time.trans tm).symm ▸ high)
      exact ⟨eq ▸ le, fun _ => hit⟩
  have path {z l} (p : Relation.TransGen (Edge (extend μ d)) z l) :
      l.view ≤ z.view ∧ (z.view ≤ l.view →
        l ∈ μ ∧ (z ∈ μ → Relation.TransGen (Edge (extend μ e)) z l)) := by
    induction p with
    | single h =>
      obtain ⟨le, mem⟩ := edge h
      exact ⟨le, fun u => ⟨mem u, fun hit => .single ⟨old_mem hit, old_mem (mem u), h.2.2⟩⟩⟩
    | tail _ h ih =>
      obtain ⟨le, mem⟩ := edge h
      refine ⟨le.trans ih.1, fun u => ?_⟩
      obtain ⟨mid, lift⟩ := ih.2 (u.trans le)
      have last := mem (ih.1.trans u)
      exact ⟨last, fun hit => (lift hit).tail ⟨old_mem mid, old_mem last, h.2.2⟩⟩
  refine ⟨⟨d, new_mem⟩, seg, apart, down, fun z cycle l hl key => ?_⟩
  obtain ⟨hit, lift⟩ := (path cycle).2 le_rfl
  rcases mem_add.mp hl with same | old
  · subst l; rw [r.time]; exact v.minimal z (lift hit) e new_mem (r.loc.symm.trans key)
  · exact v.minimal z (lift hit) l (old_mem old) key

theorem minimal_write (v : ValidMem μ) (down : Down μ a) (le : a ≤ c) (hc : Down μ c)
    (wr : Publishes μ c e) : ∃ d, Publishes μ a d ∧ Raises d e := by
  let d := {e with view := Function.update a e.loc e.time}
  have tm : d.time = e.time := by simp [d, Msg.time]
  obtain ⟨seg, lt, upd, gap⟩ := (publishes_iff v hc).mp wr
  refine ⟨d, (publishes_iff v down).mpr ?_, rfl, rfl, rfl, tm, ?_⟩
  · rw [tm]; exact ⟨seg, (le _).trans_lt lt, rfl, gap⟩
  · intro i
    by_cases eq : i = e.loc
    · subst i; exact tm.le
    · change Function.update a e.loc e.time i ≤ e.view i
      rw [upd, Function.update_of_ne eq, Function.update_of_ne eq]
      exact le i

end SSA.RAInterference.Proofs
