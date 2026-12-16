module

public import Silmaril.SSA.DeadlockOutcomes.Defs

/-! One-step expansion of the four observations on Neel Krishnaswami's pool. -/

public section

universe u

namespace SSA.DeadlockOutcomes.Proofs

open Nom

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {σ σ' : St 𝔸 S X} {w w' : W} {B : Finset 𝔸} {a : Outcome (Res 𝔸 (X × W))}

theorem restrict_empty : restrict ∅ a = a := by
  cases a with
  | exit r =>
    induction r using Res.ind
    rw [restrict, Res.nu_mk, Finset.empty_union]
  | diverge | deadlock | fault => rfl

/-- A step prefixes any run, including an infinite one. -/
theorem prepend (hs : M.PoolStep σ w B σ' w') (ha : a ∈ pool M σ' w') :
    restrict B a ∈ pool M σ w := by
  cases a with
  | exit r =>
    obtain ⟨_, _, _, ht, rfl⟩ := ha
    exact ⟨_, _, _, .step hs ht, rfl⟩
  | diverge =>
    obtain ⟨D, h, hd⟩ := ha
    refine ⟨fun s v => (s = σ ∧ v = w) ∨ D s v, .inl ⟨rfl, rfl⟩, ?_⟩
    rintro s v (⟨rfl, rfl⟩ | hv)
    · exact .inr ⟨_, _, _, hs, .inr h⟩
    rcases hd s v hv with hb | ⟨_, _, _, ht, hn⟩
    · exact .inl hb
    · exact .inr ⟨_, _, _, ht, .inr hn⟩
  | deadlock | fault =>
    obtain ⟨_, _, hr, hz⟩ := ha
    exact ⟨_, _, .step hs hr, hz⟩

/-- Expansion is valid without equivariance. Divergence uses a greatest fixed point. -/
theorem pool_unfold :
    a ∈ pool M σ w ↔ a ∈ here M σ w ∨
      ∃ B σ' w' b, M.PoolStep σ w B σ' w' ∧ b ∈ pool M σ' w' ∧ a = restrict B b := by
  constructor
  · intro h
    cases a with
    | exit r =>
      obtain ⟨_, _, _, hr, rfl⟩ := h
      cases hr with
      | done hx => exact .inl ⟨_, hx, rfl⟩
      | step hs ht => exact .inr ⟨_, _, _, .exit _, hs, ⟨_, _, _, ht, rfl⟩, rfl⟩
    | diverge =>
      obtain ⟨D, h, hd⟩ := h
      rcases hd _ _ h with hb | ⟨_, _, _, hs, hn⟩
      · exact .inl hb
      · exact .inr ⟨_, _, _, .diverge, hs, ⟨D, hn, hd⟩, rfl⟩
    | deadlock =>
      obtain ⟨_, _, hr, hz⟩ := h
      cases hr with
      | refl => exact .inl hz
      | step hs ht => exact .inr ⟨_, _, _, .deadlock, hs, ⟨_, _, ht, hz⟩, rfl⟩
    | fault =>
      obtain ⟨_, _, hr, hz⟩ := h
      cases hr with
      | refl => exact .inl hz
      | step hs ht => exact .inr ⟨_, _, _, .fault, hs, ⟨_, _, ht, hz⟩, rfl⟩
  · rintro (h | ⟨_, _, _, _, hs, ht, rfl⟩)
    · cases a with
      | exit r =>
        obtain ⟨x, hx, rfl⟩ := h
        exact ⟨∅, x, w, .done hx, rfl⟩
      | diverge =>
        exact ⟨fun s _ => ∃ i, s.tree i = some ⊥, h, fun _ _ ht => .inl ht⟩
      | deadlock | fault => exact ⟨_, _, .refl _ _, h⟩
    · exact prepend hs ht

/-- An unfinished pool with no enabled thread has only a deadlock. -/
theorem disabled_only (hnd : ¬ ∃ x, σ.Done x) (hn : ∀ i, ¬ σ.Enabled i) :
    pool M σ w = {.deadlock} := by
  ext o
  rw [pool_unfold, Set.mem_singleton_iff]
  constructor
  · rintro (ha | ⟨_, _, _, _, hs, _⟩)
    · cases o with
      | exit _ =>
        obtain ⟨x, hx, _⟩ := ha
        exact (hnd ⟨x, hx⟩).elim
      | deadlock => rfl
      | fault =>
        obtain ⟨i, hi⟩ := (show M.PoolFault σ w from ha).enabled
        exact (hn i hi).elim
      | diverge =>
        obtain ⟨i, hi⟩ := ha
        exact (hn i ⟨_, hi, σ.enabledT_bot⟩).elim
    · obtain ⟨i, hi⟩ := hs.enabled
      exact (hn i hi).elim
  · rintro rfl
    exact .inl (.inl ⟨hnd, hn⟩)

/-- The divergent tree witnesses that all-runs nonblocking does not imply termination. -/
theorem outcomes_bot : outcomes M (⊥ : Tree S.R X) w = {.diverge} := by
  ext o
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    cases o with
    | exit _ =>
      obtain ⟨_, _, _, he, _⟩ := h
      exact (M.not_exits_bot he).elim
    | diverge => rfl
    | fault => exact (M.not_faults_bot h).elim
    | deadlock =>
      obtain ⟨_, _, _, _, hr, he, _⟩ := h
      cases hr with
      | refl => exact (Tree.bot_ne_node _ _ he).elim
      | step hs _ => exact (M.not_step_bot hs).elim
  · rintro rfl
    exact M.diverges_bot

end SSA.DeadlockOutcomes.Proofs
