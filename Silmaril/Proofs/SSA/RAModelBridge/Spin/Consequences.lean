module

public import Silmaril.Proofs.SSA.RAModelBridge.Spin.Observations

public section

/-! Partial correctness, possible completion and an operational progress criterion. -/
namespace SSA.RAModelBridge.Spin.Proofs
open Nom SepAlg Ref
open scoped Pointwise
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {c d : State A X} {root : A} {B : Finset A} {g : Heap A} {Q : Set (X × Heap A)}

theorem standard_exits (hc : Certified root c.decode) (o : Res A (X × Heap A)) :
    (∃ B x d, Exits root c B x d ∧ o = Res.mk B (x, d.mem.heap)) ↔
      (Std.model A).Mt.withSched.ExitsTo (SSA.run c.pool) c.mem.heap o := by
  change _ ↔ (Std.model A).Mt.withSched.ExitsTo (SSA.run c.decode.pool) c.decode.mem.heap o
  rw [← RAModelBridge.exits_iff hc]
  constructor
  · rintro ⟨B, x, d, he, rfl⟩
    exact ⟨B, x, d.decode, exits_iff.mp ⟨d, he, rfl⟩, rfl⟩
  · rintro ⟨B, x, d, he, rfl⟩
    obtain ⟨d', he', rfl⟩ := exits_iff.mpr he
    exact ⟨B, x, d', he', rfl⟩

theorem standard_faults (hw : c.mem.WF)
    (hc : ∀ B e, Run root c B e → Current root e.pool e.mem) :
    Faults root c ↔ (Std.model A).Mt.withSched.Faults (SSA.run c.pool) c.mem.heap := by
  refine faults_iff.trans (RAModelBridge.faults_iff hw ?_)
  intro B e hr
  obtain ⟨d, h, rfl⟩ := run_iff.mpr hr
  exact hc _ _ h

theorem correct (ht : Correct root c.decode g Q) :
    ¬ Faults root c ∧ ∀ B x d, Exits root c B x d → ∃ B₁ x₁ h' w₁,
      Res.mk B (x, d.mem.heap) = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp g) ∧
        Avoids B₁ Q ∧ Join h' g w₁ ∧ (x₁, h') ∈ Q :=
  ⟨mt faults_iff.mp ht.safe, fun B x d he => ht.post B x d.decode (exits_iff.mp ⟨d, he, rfl⟩)⟩

theorem completion (ht : Total root c.decode g Q) (hr : Run root c B d) :
    ∃ B' x e, Exits root d B' x e := by
  obtain ⟨B', x, e, he⟩ := ht.completion _ _ (run_project hr)
  obtain ⟨e', he', _⟩ := exits_iff.mpr he
  exact ⟨B', x, e', he'⟩

variable {p : ℕ → State A X} {L : ℕ → Finset A}

private theorem skip_retries (hs : ∀ n, Step root (p n) (L n) (p (n + 1)))
    {n : ℕ} (k : ℕ) (ha : Advance root (p (n + k)) (L (n + k)) (p (n + k + 1))) :
    ∃ j, Advance root (p n) (L j) (p (j + 1)) := by
  induction k generalizing n with
  | zero => exact ⟨n, ha⟩
  | succ k ih =>
    rcases hs n with h | ⟨_, he, _⟩
    · exact ⟨n, h⟩
    rw [← he]
    apply ih
    simpa only [show n + 1 + k = n + k.succ by omega] using ha

/-- Projection of divergence along a path with infinitely many advancing turns. -/
theorem progress_diverges (hs : ∀ n, Step root (p n) (L n) (p (n + 1)))
    (ha : ∀ n, ∃ k, n ≤ k ∧ Advance root (p k) (L k) (p (k + 1))) :
    RAModelBridge.Diverges root (p 0).decode := by
  refine ⟨fun a => ∃ n, (p n).decode = a, ⟨0, rfl⟩, ?_⟩
  rintro a ⟨n, rfl⟩
  obtain ⟨k, hk, h⟩ := ha n
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨i, hi⟩ := skip_retries hs j h
  exact .inr ⟨_, _, advance_project hi, i + 1, rfl⟩

/-- When the abstract pool terminates, an infinite spin path eventually
stays at a single state and consists exclusively of failed probes. -/
theorem eventually_retries (hf : ¬ RAModelBridge.Diverges root (p 0).decode)
    (hs : ∀ n, Step root (p n) (L n) (p (n + 1))) :
    ∃ n, Retry root (p n) ∧ ∀ k, p (n + k) = p n ∧ L (n + k) = ∅ ∧
      ¬ Advance root (p (n + k)) (L (n + k)) (p (n + k + 1)) := by
  have hn := mt (progress_diverges hs) hf
  push Not at hn
  obtain ⟨n, hn⟩ := hn
  have hr := fun k => (hs (n + k)).resolve_left (hn _ (Nat.le_add_right n k))
  refine ⟨n, (hr 0).2.2, fun k => ⟨?_, (hr k).1, hn _ (Nat.le_add_right n k)⟩⟩
  induction k with
  | zero => rfl
  | succ k ih => exact (hr k).2.1.trans ih

/-- An abstract total triple rules out an infinite path if continuously
available advancing turns are eventually taken. This is a condition on
the choices of both threads and messages. -/
theorem no_fair_path (ht : Total root (p 0).decode g Q)
    (hs : ∀ n, Step root (p n) (L n) (p (n + 1)))
    (fair : ∀ n, (∀ k, ∃ B d, Advance root (p (n + k)) B d) →
      ∃ k, Advance root (p (n + k)) (L (n + k)) (p (n + k + 1))) : False := by
  obtain ⟨n, ⟨i, ℓ, κ, _, _, hn, _⟩, hstay⟩ := eventually_retries ht.finite hs
  have reaches : ∀ j, ∃ B, Run root (p 0) B (p j) := by
    intro j
    induction j with
    | zero => exact ⟨_, .refl _⟩
    | succ j ih =>
      obtain ⟨_, hr⟩ := ih
      exact append_turn hr (hs j)
  obtain ⟨_, hr⟩ := reaches n
  obtain ⟨_, _, _, he, hd⟩ := ht.completion _ _ (run_project hr)
  cases he with
  | refl => exact not_ended_acquire ℓ κ ((St.done_iff.mp hd).2 i _ hn)
  | step h _ =>
    obtain ⟨d, ha, _⟩ := advance_realize h
    obtain ⟨k, hk⟩ := fair n (fun k => by rw [(hstay k).1]; exact ⟨_, d, ha⟩)
    exact (hstay k).2.2 hk

end
end SSA.RAModelBridge.Spin.Proofs
