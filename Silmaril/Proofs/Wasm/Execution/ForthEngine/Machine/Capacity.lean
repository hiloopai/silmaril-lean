module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Steps

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs

open Memory (pagesFor)

variable {W E : Type} {provider : Provider W E} {b : Bounds}

private theorem counts (hb : b.valid) :
    b.code.toNat ≤ 268435455 ∧ b.data.toNat ≤ 268435455 ∧ b.returns.toNat ≤ 268435455 := hb

private theorem pagesBound (hb : b.valid) {s : State} (h : Fits b s) :
    pagesFor s.size ≤ 65536 := by
  have := counts hb
  unfold Fits at h
  unfold pagesFor State.size
  omega

private theorem externalPages {c : Config W} (hb : b.valid) (h : c.Valid b)
    {req : Request} (ha : (Action.external req).Valid b c.state) :
    (Action.external req).pagesAfter c.pages ≤ 65536 := by
  have := counts hb
  have := h.2.2
  simp only [Action.Valid] at ha
  simp only [Action.pagesAfter, pagesFor]
  omega

theorem handles {c d : Config W} {a : Action} {sig : Signal E}
    (hb : b.valid) (h : c.Valid b) (ha : a.Valid b c.state)
    (hr : Handles provider c a d sig) :
    d.Valid b ∧ c.pages ≤ d.pages ∧ d.state.code = c.state.code ∧
      (sig ≠ .status .ok → d.state = c.state) := by
  cases hr with
  | «local» r =>
    exact ⟨⟨ha.1, Nat.le_max_right _ _, Nat.max_le.mpr ⟨h.2.2, pagesBound hb ha.1⟩⟩,
      Nat.le_max_left _ _, ha.2.1, fun hn => ha.2.2 (fun e => hn (congrArg _ e))⟩
  | trap _ | thrown _ =>
    exact ⟨⟨h.1, Nat.le_trans h.2.1 (Nat.le_max_left _ _), externalPages hb h ha⟩,
      Nat.le_max_left _ _, rfl, fun _ => rfl⟩
  | @values req w xs _ arity =>
    have hl : (commit c.state req xs).data.length = req.rest.length + req.outputs := by
      simp [commit, State.next, arity, Nat.add_comm]
    refine ⟨⟨⟨h.1.1, ?_, h.1.2.2⟩, ?_, externalPages hb h ha⟩,
      Nat.le_max_left _ _, rfl, fun hn => (hn rfl).elim⟩
    · rw [hl]; exact ha
    · have := h.2.1
      simp only [pagesFor, State.size, Action.pagesAfter, commit, State.next,
        List.length_append, List.length_reverse, arity] at *
      omega

end Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs
