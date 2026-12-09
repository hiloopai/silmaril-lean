module
public import Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Proofs
open Silmaril.Wasm.Execution.Core ImportFamily ImportFamilyFinite
variable {k : Nat} {host : HostSemantics (Fin k)} {R : CoreReplies k} {D : Fin k → Store (Fin k) → Prop}
variable {hk : Bound k} {schedule : List (Fin k)}

theorem eligible_reached {a : Control k} (he : EligibleD R D hk schedule a) : ReachedD R D hk schedule := by
  cases a <;> try exact False.elim he
  exact ⟨_, _, _, _, he.1, he.2⟩

/-- Every actual transition strictly decreases, except the actual eligible D self-step. -/
theorem descent (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hd : DivergenceAdequate host R D hk schedule) {a : Control k} {d : Config (Fin k)}
    (hp : Admitted R hk schedule a) (hs : Step .spec host (config hk schedule a) d) :
    ∃ b, d = config hk schedule b ∧ Admitted R hk schedule b ∧
      ((stage schedule b < stage schedule a ∨ (stage schedule b = stage schedule a ∧ residue b < residue a)) ∨
        (b = a ∧ EligibleD R D hk schedule a)) := by
  cases a with
  | entry => exact ⟨.invocation, start_inv hs, trivial, .inl (.inl (by simp [stage]))⟩
  | invocation => exact ⟨.body schedule [] (store hk schedule), invoke_inv hs, .initial, .inl (.inl (by simp [stage]))⟩
  | body remaining p s =>
    cases remaining with
    | nil => exact ⟨.frame s (.values p), body_nil_inv p s hs, .values hp, .inl (.inl (by simp [stage]))⟩
    | cons i rest =>
      exact ⟨.parked i rest p s, body_call_inv i rest p s (hl _ _ _ _ hp) hs, hp,
        .inl (.inl (by simp [stage]; omega))⟩
  | parked i remaining p s =>
    rcases (parked_step_iff ha hl i remaining p s hp d).mp hs with ⟨q, t, hq, he⟩ | ⟨t, ht, he⟩ | ⟨hD, he⟩
    · exact ⟨.body remaining (p ++ q) t, he, .values hp hq, .inl (.inl (by simp [stage]))⟩
    · exact ⟨.trapped (CallSchedule.coreValues p) (calls hk remaining) t, he, .trap hp ht, .inl (.inl (by simp [stage]))⟩
    · exact ⟨.parked i remaining p s, he, hp, .inr ⟨rfl, hp, (hd _ _ _ _ hp).mp hD⟩⟩
  | trapped w tail s =>
    rcases trapped_descent w tail s hs with ⟨u, rest, hr, he⟩ | he
    · exact ⟨.trapped u rest s, he, hp, .inl (.inr ⟨rfl, by simp only [residue]; omega⟩)⟩
    · exact ⟨.frame s .trap, he, hp, .inl (.inl (by simp [stage]))⟩
  | frame s r =>
    obtain ⟨hv, he⟩ := (frame_step_iff s r _).mp hs
    exact ⟨.done s r, he, ⟨hp, hv⟩, .inl (.inl (by simp [stage]))⟩
  | done s r => exact False.elim (Step.result_stuck r.toCore hs)

/-- Reuse the installed all-entry actual-Step closure at an arbitrary reached state. -/
theorem reachable_descent (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hd : DivergenceAdequate host R D hk schedule) {c e d : Config (Fin k)}
    (hi : Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore (source hk schedule) (coreSupplied k) c)
    (hr : Steps .spec host c e) (hs : Step .spec host e d) :
    ∃ a b, e = config hk schedule a ∧ d = config hk schedule b ∧ Admitted R hk schedule a ∧ Admitted R hk schedule b ∧
      ((stage schedule b < stage schedule a ∨ (stage schedule b = stage schedule a ∧ residue b < residue a)) ∨
        (b = a ∧ EligibleD R D hk schedule a)) := by
  obtain ⟨a, rfl, hp⟩ := admitted_reachable ha hl hi hr
  obtain ⟨b, he, hb, hm⟩ := descent ha hl hd hp hs
  exact ⟨a, b, rfl, he, hp, hb, hm⟩

theorem noneligible_descent (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hd : DivergenceAdequate host R D hk schedule) {a : Control k} {d : Config (Fin k)}
    (hp : Admitted R hk schedule a) (hn : ¬ EligibleD R D hk schedule a) (hs : Step .spec host (config hk schedule a) d) :
    ∃ b, d = config hk schedule b ∧ Admitted R hk schedule b ∧
      (stage schedule b < stage schedule a ∨ (stage schedule b = stage schedule a ∧ residue b < residue a)) := by
  obtain ⟨b, he, hb, hr | ⟨_, hD⟩⟩ := descent ha hl hd hp hs
  · exact ⟨b, he, hb, hr⟩
  · exact False.elim (hn hD)

/-- Actual infinite trace unfolding; neither finite exclusion nor local terminality. -/
theorem no_divergence (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hd : DivergenceAdequate host R D hk schedule) (hn : ¬ ReachedD R D hk schedule)
    {a : Control k} (hp : Admitted R hk schedule a) : ¬ Diverges .spec host (config hk schedule a) := by
  have aux : ∀ m n a, stage schedule a = m → residue a = n → Admitted R hk schedule a →
      ¬ Diverges .spec host (config hk schedule a) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro n
      induction n using Nat.strong_induction_on with
      | ind n jh =>
        intro a hm hn' hp hdiv
        obtain ⟨d, hs, hrest⟩ := hdiv.unfold
        obtain ⟨b, he, hb, (hmajor | ⟨heq, hminor⟩) | ⟨_, hD⟩⟩ := descent ha hl hd hp hs
        · rw [he] at hrest
          exact ih (stage schedule b) (by omega) (residue b) b rfl rfl hb hrest
        · rw [he] at hrest
          exact jh (residue b) (by omega) b (by omega) rfl hb hrest
        · exact hn (eligible_reached hD)
  exact aux (stage schedule a) (residue a) a rfl rfl hp
end Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Proofs
