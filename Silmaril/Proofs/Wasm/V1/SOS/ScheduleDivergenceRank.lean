module
public import Silmaril.Wasm.V1.SOS.ScheduleDivergence.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleDivergence.Proofs
open Silmaril.Wasm.Execution.Core CallSchedule
variable {host : HostSemantics Bool} {R : Replies} {D : Bool → Store Bool → Prop} {schedule : List Bool}

theorem descent (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    {a : Control} {d : Config Bool} (hp : Admitted R schedule a) (hs : Step .spec host (config a) d) :
    ∃ b, d = config b ∧ Admitted R schedule b ∧
      ((stage b < stage a ∨ (stage b = stage a ∧ residue b < residue a)) ∨ ReachedD R D schedule) := by
  cases a with
  | body remaining p s =>
    cases remaining with
    | nil => exact ⟨.frame s (.values p), body_nil_inv p s hs, .values hp, .inl (.inl (by simp [stage]))⟩
    | cons b rest =>
      exact ⟨.parked b rest p s, body_call_inv b rest p s (hl _ _ _ _ hp) hs, hp,
        .inl (.inl (by simp [stage]; omega))⟩
  | parked b remaining p s =>
    rcases (parked_step_iff ha hl b remaining p s hp d).mp hs with ⟨q, t, hq, he⟩ | ⟨t, ht, he⟩ | ⟨hD, he⟩
    · exact ⟨.body remaining (p ++ q) t, he, .values hp hq, .inl (.inl (by simp [stage]))⟩
    · exact ⟨.trapped (coreValues p) (calls remaining) t, he, .trap hp ht, .inl (.inl (by simp [stage]))⟩
    · exact ⟨.parked b remaining p s, he, hp, .inr ⟨b, remaining, p, s, hp, (hd _ _ _ _ hp).mp hD⟩⟩
  | trapped w tail t =>
    rcases trapped_descent w tail t hs with ⟨u, rest, hr, he⟩ | he
    · exact ⟨.trapped u rest t, he, hp, .inl (.inr ⟨rfl, by simp only [residue]; omega⟩)⟩
    · exact ⟨.frame t .trap, he, hp, .inl (.inl (by simp [stage]))⟩
  | frame t r =>
    obtain ⟨hv, he⟩ := (frame_step_iff t r _).mp hs
    exact ⟨.done t r, he, ⟨hp, hv⟩, .inl (.inl (by simp [stage]))⟩
  | done t r => exact False.elim (Step.result_stuck r.toCore hs)

/-- Global negative direction: unfold the actual infinite trace and descend lexicographically. -/
theorem no_divergence (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    (hn : ¬ ReachedD R D schedule) {a : Control} (hp : Admitted R schedule a) : ¬ Diverges .spec host (config a) := by
  have aux : ∀ k l a, stage a = k → residue a = l → Admitted R schedule a → ¬ Diverges .spec host (config a) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro l
      induction l using Nat.strong_induction_on with
      | ind l jl =>
        intro a hk hl' hp hdiv
        obtain ⟨d, hs, hrest⟩ := hdiv.unfold
        obtain ⟨b, he, hb, (hmajor | ⟨heq, hminor⟩) | hD⟩ := descent ha hl hd hp hs
        · rw [he] at hrest
          exact ih (stage b) (by omega) (residue b) b rfl rfl hb hrest
        · rw [he] at hrest
          exact jl (residue b) (by omega) b (by omega) rfl hb hrest
        · exact hn hD
  exact aux (stage a) (residue a) a rfl rfl hp
end Silmaril.Wasm.V1.SOS.ScheduleDivergence.Proofs
