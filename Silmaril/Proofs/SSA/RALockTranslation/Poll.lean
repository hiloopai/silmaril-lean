module

public import Silmaril.SSA.RALockTranslation.Poll.Defs

/-! Poll a protected cell in Neel Krishnaswami's §8.7 and §9.4(d)
machines. A held view crosses a back edge in the RA loop.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] [DecidableEq L]
  {El : Srt → Type} [∀ i, Nominal A (El i)]
  (g : Registry A L El) (i : L) (x τ : A)
  {ready : Val A → Bool} {Q : Set (Val A × Heap A)} {s t : Finset A}

omit [Infinite A] in
private theorem supports_idle :
    Supports (↑(∅ : Finset A) : Set A) (Tree.ret (R := (heapSig A).R) ()) := by
  intro π _
  rw [Tree.smul_ret]

private theorem poll_round (hr : FunSupports (↑s : Set A) ready) (b : Bool) :
    Plan g τ false (pollHeld i b) (Sum.elim (fun _ => ∅) (pollHeld i))
      (sourcePoll g i x ready b) (reservedPoll g i x τ ready b) := by
  cases b
  · have h := Plan.block (g := g) (τ := τ) (retire := false) [i] [] ∅ {i}
      (by simp) (by simp) (by simp) (by simp) (by simp) supports_idle (fun _ => Acts.ret _ _)
    exact plan_map (next := Sum.elim (fun _ : Val A => ∅) (pollHeld i)) h (fun _ => .inr true) (s := ∅) (fun _ _ _ => rfl)
      (fixed_reserves g {i}) (fun _ => rfl)
  have h := Plan.block (g := g) (τ := τ) (retire := false) [] [i] {i} ∅
    (by simp) (by simp) (by simp) (by simp) (by simp) (supports_headRead x)
    (fun _ => Acts.op (by intro e; cases e))
  refine plan_map h (retry ready) (s := s) ?_ (fixed_reserves g ∅) ?_
  · intro π hf v
    have e : ready v = ready (π • v) := hr π hf v
    unfold retry
    rw [← e]
    split <;> rfl
  · intro v
    unfold retry
    split <;> rfl

omit [Infinite A] in
private theorem supports_branches {T : Type} [MulAction (FinPerm A) T] {f : Bool → T}
    (h : ∀ b, ∃ v : Finset A, Supports (↑v : Set A) (f b)) :
    ∃ v : Finset A, FunSupports (↑v : Set A) f := by
  obtain ⟨a, ha⟩ := h false
  obtain ⟨b, hb⟩ := h true
  refine ⟨a ∪ b, ?_⟩
  rintro π hπ (_ | _)
  · exact ha π (fun i hz => hπ i (Finset.mem_union_left _ hz))
  · exact hb π (fun i hz => hπ i (Finset.mem_union_right _ hz))

private def polling : Set (Bool × Heap A) :=
  {z | if z.1 then z.2 ∈ guard (g.inv i) else z.2 = emp}

omit [DecidableEq L] in
private theorem supports_polling : Supports (↑(g.inv i).s : Set A) (polling g i) := by
  refine supports_set ?_
  rintro π hp ⟨_ | _, w⟩ hw
  · change w = emp at hw
    change π • w = emp
    rw [hw, NomSepAlg.smul_emp]
  exact (supports_guard (g.inv i)).smul_mem hp hw

omit [DecidableEq L] in
private theorem poll_step (hq : Supports (↑t : Set A) Q)
    (cell : ∀ h ∈ guard (g.inv i), ∃ v, h.val x = some v ∧ (ready v = true → (v, emp) ∈ Q))
    (hr : FunSupports (↑s : Set A) ready) (b : Bool) :
    (heapThreads A).Triple (sourcePoll g i x ready b)
      {h | (b, h) ∈ polling g i} (sumPost Q (polling g i)) := by
  have hp := supports_sumPost hq (supports_polling g i)
  cases b
  · obtain ⟨_, hs⟩ := (sourceBlock_code g [i] [] supports_idle).2
    have hz := RA.supports_snd_mem (B := Unit) (supports_guard (g.inv i))
    refine Triple.bind source_equivariant hs hz hp ?_ (fun _ => Triple.ret hp (fun _ h => h))
    apply (block_iff g [i] [] supports_idle hz).mpr
    refine Triple.ret hz ?_
    rintro w ⟨p, k, rfl, hk, j⟩
    exact join_func (join_comm (join_emp k)) j ▸ hk
  let R := {p : Val A × Heap A | p.2 = emp ∧ (ready p.1 = true → p ∈ Q)}
  have hR : Supports (↑(s ∪ t) : Set A) R := by
    apply supports_set
    rintro π hf ⟨v, h⟩ ⟨rfl, hit⟩
    refine ⟨NomSepAlg.smul_emp _, fun hv => hq.smul_mem (fun a ha => hf a (Finset.mem_union_right _ ha)) ?_⟩
    have eq : ready v = ready (π • v) := hr π (fun a ha => hf a (Finset.mem_union_left _ ha)) v
    exact hit (eq.trans hv)
  obtain ⟨_, hs⟩ := (sourceBlock_code g [] [i] (supports_headRead x)).2
  refine Triple.bind source_equivariant hs hR hp ?_ ?_
  · apply (block_iff g [] [i] (supports_headRead x) hR).mpr
    obtain ⟨_, hh⟩ := supports_restored g [i] hR
    refine LocalAct.triple Heap.w1 (heap_localAct _) hh ?_
    intro w hw
    obtain ⟨v, hv, post⟩ := cell w hw
    refine ⟨by rw [SSA.step_read, hv]; exact Option.some_ne_none _, ?_⟩
    intro O B y z ho hm hb _ _
    obtain ⟨_, rfl, rfl⟩ := SSA.read_mem hv ho hm hb
    exact ⟨emp, _, ⟨rfl, post⟩, hw, join_comm (join_emp _)⟩
  intro v
  refine Triple.ret hp ?_
  rintro w ⟨hw, hit⟩
  unfold retry
  split
  · exact hit (by assumption)
  · exact hw

/-- Every guarded heap supplies a readable value. Only the accepted
ones need satisfy the exit post. No assumption that a poll succeeds. -/
theorem poll_source (hr : FunSupports (↑s : Set A) ready) (hq : Supports (↑t : Set A) Q)
    (cell : ∀ h ∈ guard (g.inv i), ∃ v, h.val x = some v ∧ (ready v = true → (v, emp) ∈ Q)) :
    (heapThreads A).Triple (Tree.dagger (sourcePoll g i x ready) false) {emp} Q := by
  have code b := plan_source (poll_round g i x x hr b)
  obtain ⟨_, sup⟩ := supports_branches (fun b => (code b).2)
  have hp := supports_sumPost hq (supports_polling g i)
  exact (Thread.dagger source_equivariant sup hq hp (fun b =>
    ⟨(code b).1, poll_step g i x hq cell hr b, (code b).2, ⟨_, hp⟩⟩) false).triple

/-- A syntactic compilation witness independent of the heap
contract. One back edge carries an outstanding view reservation. -/
theorem poll_plan (hr : FunSupports (↑s : Set A) ready) :
    Plan g τ false ∅ (fun _ => ∅) (Tree.dagger (sourcePoll g i x ready) false)
      (Tree.dagger (reservedPoll g i x τ ready) false) := by
  have pl := poll_round g i x τ hr
  obtain ⟨_, hu⟩ := supports_branches (fun b => (plan_source (pl b)).2)
  obtain ⟨_, hv⟩ := supports_branches (fun b => ⟨_, supports_reserves g (pollHeld i b)⟩)
  obtain ⟨_, hw⟩ := supports_branches (fun b => (plan_target (pl b)).2)
  exact Plan.loop hu hw hv pl false

/-- The registered RA loop preserves the private view key and
restores its lock before testing the reply. -/
theorem poll_thread (hr : FunSupports (↑s : Set A) ready) (hq : Supports (↑t : Set A) Q)
    (cell : ∀ h ∈ guard (g.inv i), ∃ v, h.val x = some v ∧ (ready v = true → (v, emp) ∈ Q)) :
    (raLockM A (Val A) El).Thread (Registered g)
      (Tree.dagger (reservedPoll g i x τ ready) false) (pre τ {emp}) (post τ Q) := by
  have h := plan_thread (poll_plan g i x τ hr) (fixed_reserves g ∅) hq (poll_source g i x hr hq cell)
  change (raLockM A (Val A) El).Thread (Registered g) _ (holding g τ {emp} ∅) (heldPost g τ Q ∅) at h
  rwa [holding_empty, heldPost_empty] at h

end SSA.RALockTranslation.Proofs
