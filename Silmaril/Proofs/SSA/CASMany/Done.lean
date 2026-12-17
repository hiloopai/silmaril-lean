module

public import Silmaril.SSA.CASMany.Run.Defs

public section
namespace SSA.CASMany.Proofs

open Nom RAV
variable {A : Type} [DecidableEq A] {s : Finset (Thr A)}
    {b : Tally (Thr A)} {l : A} {σ : Pool A} {x : Val A}

theorem enabled (hs : Roster l s b σ) (v : Valid s b) {i : Thr A} (hi : i ∈ b.pending) :
    σ.Enabled i :=
  ⟨_, offer hs v hi, σ.enabledT_node Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr⟩

theorem no_bot (hs : Roster l s b σ) : ¬ ∃ i, σ.tree i = some ⊥ := by
  rintro ⟨i, here⟩
  have hi := hs.threads ▸ St.mem_threads.mpr ⟨_, here⟩
  have eq := Option.some.inj (here.symm.trans (hs.tree _ hi))
  unfold Tally.code at eq
  split at eq
  · exact Tree.bot_ne_node _ _ (eq.trans (round ..))
  · exact Tree.bot_ne_ret _ eq

theorem results (hs : Roster l s b σ) (v : Valid s b) (endRun : b.pending = ∅) :
    b.writes = s.card ∧ Results s σ b.value := by
  have eq : b.writes = s.card := by simpa [endRun] using v.count
  refine ⟨eq, hs.threads, ?_, ?_, ?_⟩
  · intro i hi; simpa [Tally.code, endRun] using hs.tree i hi
  · exact fun i hi => eq ▸ v.old i hi (by simp [endRun])
  · intro j hj
    simpa [endRun] using v.once j (eq.symm ▸ hj)

theorem done {rank : Thr A → ℕ} (h : Results s σ rank) : σ.Done (.num (rank Thr.main)) := by
  refine St.done_iff.2 ⟨h.tree _ (h.threads ▸ σ.main_mem_threads), fun i _ e => ?_⟩
  have hi := h.threads ▸ St.mem_threads.mpr ⟨_, e⟩
  exact .inl ⟨_, Option.some.inj (e.symm.trans (h.tree i hi))⟩

theorem finished (hs : Roster l s b σ) (v : Valid s b) (h : σ.Done x) :
    b.pending = ∅ ∧ x = .num (b.value Thr.main) := by
  have emp : b.pending = ∅ := by
    by_contra e
    obtain ⟨_, hi⟩ := Finset.nonempty_iff_ne_empty.2 e
    exact St.not_done_of_enabled (enabled hs v hi) ⟨_, h⟩
  exact ⟨emp, h.unique (done (results hs v emp).2)⟩

theorem alive (hs : Roster l s b σ) (v : Valid s b) :
    (∃ x, σ.Done x) ∨ ∃ i, σ.Enabled i := by
  obtain emp | ⟨i, hi⟩ := b.pending.eq_empty_or_nonempty
  · exact .inl ⟨_, done (results hs v emp).2⟩
  · exact .inr ⟨i, enabled hs v hi⟩

theorem rename_result {rank rank' : Thr A → ℕ} (h : Results s σ rank)
    (e : ∀ i ∈ s, rank i = rank' i) : Results s σ rank' := by
  refine ⟨h.threads, fun i hi => (e i hi) ▸ h.tree i hi, fun i hi => (e i hi) ▸ h.lt i hi, ?_⟩
  intro j hj
  obtain ⟨i, ⟨hi, eq⟩, uniq⟩ := h.once j hj
  exact ⟨i, ⟨hi, (e i hi).symm.trans eq⟩, fun a ha => uniq a ⟨ha.1, (e a ha.1).trans ha.2⟩⟩

end SSA.CASMany.Proofs
