module

public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs

public section

/-! # Proofs: the text resolver stores detached bodies

`Resolve.module_` writes the payload's `code` in one loop, appending
`{ locals := ls, body := (detachHints b).1 }` for each function, and passes the
accumulator unchanged to the payload. `resolve_payload_detached` follows the program:
`forIn_inv` carries the invariant through the loop, and the binds after it are walked
by `ex_bind_ok`/`st_bind_ok`, splitting on every `match` and `if`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full

theorem ex_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem st_bind_ok {σ ε α β : Type} {x : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β}
    {s : σ} {r : β × σ} (h : (x >>= f).run s = .ok r) :
    ∃ a s1, x.run s = .ok (a, s1) ∧ (f a).run s1 = .ok r := by
  simp only [StateT.run, bind, StateT.bind] at h
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := ex_bind_ok h
  exact ⟨a, s1, h1, h2⟩

/-- An invariant of a `forIn` loop in `StateT σ (Except ε)`, for any successful run. -/
theorem forIn_inv {σ ε α β : Type} (P : β → Prop)
    (f : α → β → StateT σ (Except ε) (ForInStep β))
    (hf : ∀ x b s r s', P b → (f x b).run s = .ok (r, s') → P r.value) :
    ∀ (xs : List α) (b : β) (s : σ) r s', P b → (forIn xs b f).run s = .ok (r, s') → P r
  | [], b, s, r, s', hb, h => by
    simp only [List.forIn_nil, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact hb
  | x :: xs, b, s, r, s', hb, h => by
    rw [List.forIn_cons] at h
    obtain ⟨st, s1, h1, h2⟩ := st_bind_ok h
    have hv := hf x b s st s1 hb h1
    cases st with
    | done c =>
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact hv
    | yield c => exact forIn_inv P f hf xs c s1 r s' hv h2

set_option maxHeartbeats 1000000 in
theorem resolve_payload_detached {opts : Resolve.Options} {m0 : Target.Text.Module}
    {o : Target.Output} (h : Resolve.module_ opts m0 = .ok o) :
    ∀ c ∈ o.payload.code, ∃ b, c.body = (Target.detachHints b).1 := by
  unfold Resolve.module_ at h
  obtain ⟨_, _, h⟩ := ex_bind_ok h
  obtain ⟨_, _, h⟩ := ex_bind_ok h
  obtain ⟨⟨_, _, _⟩, _, h⟩ := ex_bind_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := ex_bind_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := ex_bind_ok h
  obtain ⟨⟨o', _⟩, hrest, h⟩ := ex_bind_ok h
  cases h
  obtain ⟨⟨code, _, _, _⟩, _, hloop, hrest⟩ := st_bind_ok hrest
  -- The loop: every appended body is `(detachHints b).1`.
  have hcode : ∀ c ∈ code, ∃ b, c.body = (Target.detachHints b).1 := by
    refine forIn_inv (P := fun r => ∀ c ∈ r.1, ∃ b, c.body = (Target.detachHints b).1)
      _ ?_ _ _ _ _ _ (by simp) hloop
    intro x b s r s' hb h
    repeat' (first | (obtain ⟨_, _, _, h⟩ := st_bind_ok h) | (split at h))
    all_goals
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      intro c hc
      simp only [ForInStep.value, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hb c hc
      · exact ⟨_, (congrArg Prod.fst ‹Target.detachHints _ = _›).symm⟩
  -- After the loop, the accumulator is the payload's `code`.
  repeat' (first | (obtain ⟨_, _, _, hrest⟩ := st_bind_ok hrest) | (split at hrest))
  all_goals
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hrest
    obtain ⟨rfl, -⟩ := hrest
    exact hcode

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
