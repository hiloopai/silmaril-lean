module

public import Silmaril.Proofs.SSA.RAHistoryCompression.Update

public section

namespace SSA.RAF.Proofs

variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {J : Archive A}
  {m : RAV.Mem A} {U V : RA.View A} {x : A}

private theorem fault_at (h : Related D J m) (k : Views J U V) {P : Prop}
    (absent : m.val x = none → P)
    (present : ∀ t (ht : 0 < t) v Z, m.val x = some ⟨.one t ht (v, Z)⟩ → (P ↔ V.ts x < t)) :
    P ↔ ¬(J x).live ∨ U.ts x < (J x).na := by
  by_cases hl : (J x).live
  · obtain ⟨t, ht, b, W, Z, hn, he, hv, hm⟩ := current h hl
    have seen := (live_clock k (h.bound x) hl ht hn).2
    rw [present _ _ _ _ hm]
    simp only [hl, not_true_eq_false, false_or, ← not_le, seen]
  · have he : m.val x = none := by by_contra e; exact hl (live_of_cell h e)
    exact ⟨fun _ => .inl hl, fun _ => absent he⟩

theorem fault_iff (h : Related D J m) (k : Views J U V) (e : Event A) :
    CompactFault m V e ↔ FullFault J U e := by
  cases e with
  | alloc x v =>
    unfold CompactFault FullFault
    simp [RAV.step_alloc]
  | read x v =>
    have hi : FullFault J U (.read x v) ↔ ¬(J x).live ∨ U.ts x < (J x).na := by
      unfold FullFault
      by_cases hl : (J x).live
      · simp only [raceII_iff (h.bound x) (tip_ne hl), or_self]
      · simp [hl]
    rw [hi]
    refine fault_at h k (fun he => RAV.step_read_none he) ?_
    intro t ht b Z he
    by_cases hv : V.ts x < t <;> simp [CompactFault, RAV.mach, RAV.step, he, hv]
    rfl
  | write x v =>
    refine fault_at h k (fun he => RAV.step_write_none he) ?_
    intro t ht b Z he
    by_cases hv : V.ts x < t <;> simp [CompactFault, RAV.mach, RAV.step, he, hv]
    rfl
  | free x =>
    refine fault_at h k (fun he => RAV.step_free_none he) ?_
    intro t ht b Z he
    by_cases hv : V.ts x < t <;> simp [CompactFault, RAV.mach, RAV.step, he, hv]
    rfl

end SSA.RAF.Proofs
