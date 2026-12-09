module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs

public section

/-! # Proofs: the binary decoder stores detached bodies

`Binary.Decode.decodeBodies` builds the code list in one loop, appending
`{ locals := ls, body := b }` where `(b, ordinals) := detachHints is`, and
`decodeModule` puts that list in the payload (`{ a.m with code := codes }`).
`decodeModule_payload_detached` follows the program: `forIn_inv` carries the invariant
through the loop, and the binds around it are walked by `bind_ok`, splitting on every
`match` and `if`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.DecodedDetached

open Silmaril.Wasm.Wax.Full

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- An invariant of a `forIn` loop in `Except ε`, for any successful run. -/
theorem forIn_inv {ε α β : Type} (P : β → Prop) (f : α → β → Except ε (ForInStep β))
    (hf : ∀ x b r, P b → f x b = .ok r → P r.value) :
    ∀ (xs : List α) (b : β) r, P b → forIn xs b f = .ok r → P r
  | [], b, r, hb, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hb
  | x :: xs, b, r, hb, h => by
    rw [List.forIn_cons] at h
    obtain ⟨st, h1, h2⟩ := bind_ok h
    have hv := hf x b st hb h1
    cases st with
    | done c =>
      simp only [pure, Except.pure, Except.ok.injEq] at h2
      exact h2 ▸ hv
    | yield c => exact forIn_inv P f hf xs c r hv h2

/-- Every code entry `decodeBodies` returns has a detached body. -/
theorem decodeBodies_detached {a : Binary.Decode.Acc} {t : Binary.Decode.HintTable}
    {r : List Target.Code × List (Nat × Target.CodeMetadata) × List Binary.Decode.Normalized}
    (h : Binary.Decode.decodeBodies a t = .ok r) :
    ∀ c ∈ r.1, ∃ b, c.body = (Target.detachHints b).1 := by
  unfold Binary.Decode.decodeBodies at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨⟨codes, _, _⟩, hloop, h⟩ := bind_ok h
  have hcodes : ∀ c ∈ codes, ∃ b, c.body = (Target.detachHints b).1 := by
    refine forIn_inv (P := fun r => ∀ c ∈ r.1, ∃ b, c.body = (Target.detachHints b).1)
      _ ?_ _ _ _ (by simp) hloop
    intro x b r hb h
    repeat' (first | (obtain ⟨_, _, h⟩ := bind_ok h) | (split at h) | (simp only [] at h))
    all_goals
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro c hc
      simp only [ForInStep.value, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hb c hc
      · exact ⟨_, rfl⟩
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact h ▸ hcodes

set_option maxHeartbeats 1000000 in
theorem decodeModule_payload_detached {bytes : ByteArray} {d : Binary.Decode.Decoded}
    (h : Binary.Decode.decodeModule bytes = .ok d) :
    ∀ c ∈ d.output.payload.code, ∃ b, c.body = (Target.detachHints b).1 := by
  unfold Binary.Decode.decodeModule at h
  repeat' (first | (obtain ⟨_, _, h⟩ := bind_ok h) | (split at h) | (simp only [] at h))
  all_goals
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact decodeBodies_detached ‹_›

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.DecodedDetached
