module
public import Silmaril.Wasm.V1.SOS.CallDivergence.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallDivergence.Proofs
open Silmaril.Wasm.Execution.Core CallSequence
variable {host : HostSemantics Unit} {R : Replies} {D : Store Unit → Prop} {n : Nat}

theorem descent (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n)
    {a : Control} {d : Config Unit} (hp : Admitted R n a) (hs : Step .spec host (config a) d) :
    ∃ b, d = config b ∧ Admitted R n b ∧
      ((stage b < stage a ∨ (stage b = stage a ∧ residue b < residue a)) ∨ ReachedD R D n) := by
  cases a with
  | body k p s =>
    cases k with
    | zero =>
      have he : body 0 p s = CallerPolicy.config (.label s (.values p)) := by
        simp [body, calls, CallerPolicy.config]; rfl
      have hh : Step .spec host (CallerPolicy.config (.label s (.values p))) d := by
        simpa only [config, he] using hs
      exact ⟨.frame s (.values p), CallerPolicy.label_successor hh, .values hp, .inl (.inl (by simp [stage]))⟩
    | succ k =>
      exact ⟨.parked k p s, body_call_inv k p s (hl _ _ _ hp) hs, hp, .inl (.inl (by simp [stage]; omega))⟩
  | parked k p s =>
    rcases (parked_step_iff ha hl k p s hp d).mp hs with ⟨q, t, hq, he⟩ | ⟨t, ht, he⟩ | ⟨hD, he⟩
    · exact ⟨.body k (p ++ q) t, he, .values hp hq, .inl (.inl (by simp [stage]))⟩
    · exact ⟨.trapped (coreValues p) (calls k) t, he, .trap hp ht, .inl (.inl (by simp [stage]))⟩
    · exact ⟨.parked k p s, he, hp, .inr ⟨k, p, s, hp, (hd k p s hp).mp hD⟩⟩
  | trapped w tail t =>
    rcases trapped_descent w tail t hs with ⟨u, rest, hr, he⟩ | ⟨_, _, he⟩
    · exact ⟨.trapped u rest t, he, hp, .inl (.inr ⟨rfl, by simp only [residue]; omega⟩)⟩
    · exact ⟨.frame t .trap, he, hp, .inl (.inl (by simp [stage]))⟩
  | frame t r =>
    obtain ⟨hv, he⟩ := (CallerPolicy.frame_step_iff t r _).mp hs
    exact ⟨.done t r, he, ⟨hp, hv⟩, .inl (.inl (by simp [stage]))⟩
  | done t r => exact False.elim (Step.result_stuck r.toCore hs)

/-- Well-founded actual-step descent, independently of finite finish classification. -/
theorem no_divergence (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n)
    (hn : ¬ ReachedD R D n) {a : Control} (hp : Admitted R n a) : ¬ Diverges .spec host (config a) := by
  have aux : ∀ k l a, stage a = k → residue a = l → Admitted R n a → ¬ Diverges .spec host (config a) := by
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
end Silmaril.Wasm.V1.SOS.CallDivergence.Proofs
