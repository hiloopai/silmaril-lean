module

public import Silmaril.Calculi.ForspLisp.Spec
public import Silmaril.Calculi.ForspLisp.Profiles

/-! # Adding primitive names preserves successful runs -/

public section
namespace Silmaril.Calculi.ForspLisp.Proofs

variable {p q : Profile}

theorem stepExtends (h : Extends p q) (s : State) :
    step p s = step q s ∨ ∃ x, step p s = .error (.unbound x) := by
  cases s with
  | eval e env k =>
    simp only [step]
    cases e.view with
    | var x =>
      cases hv : env.lookup x with
      | some => left; simp [resolve, hv]
      | none =>
        cases ha : p x with
        | none => right; exact ⟨x, by simp [resolve, hv, ha, State.reply]⟩
        | some op => left; simp [resolve, hv, ha, h x op ha]
    | _ => exact .inl rfl
  | args f es vs env k =>
    cases es with
    | cons => exact .inl rfl
    | nil =>
      cases f with
      | builtin x =>
        cases ha : p x with
        | none => right; exact ⟨x, by simp [step, invoke, ha]; rfl⟩
        | some op => left; simp [step, invoke, ha, h x op ha]
      | _ => exact .inl rfl
  | ret v k => cases k <;> exact .inl rfl
  | _ => exact .inl rfl

theorem runExtends (h : Extends p q) (n : Nat) (s : State) :
    run p n s = run q n s ∨ ∃ x, run p n s = .error (.unbound x) := by
  induction n generalizing s with
  | zero => exact .inl rfl
  | succ n ih =>
    simp only [run]
    split
    · exact .inl rfl
    · rcases stepExtends h s with eq | ⟨x, hx⟩
      · rw [← eq]
        exact ih _
      · right
        refine ⟨x, ?_⟩
        rw [hx]
        cases n <;> rfl

theorem preserves (h : Extends p q) {n : Nat} {s : State} {v : Value}
    (hv : run p n s = .done v) : run q n s = .done v := by
  rcases runExtends h n s with eq | ⟨_, hf⟩
  · exact eq.symm.trans hv
  · cases hv.symm.trans hf

end Silmaril.Calculi.ForspLisp.Proofs
