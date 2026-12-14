module

public import Silmaril.Calculi.Forth.Effects.Models
public import Silmaril.Calculi.Forth.Effects.Spec

public section

namespace Silmaril.Calculi.Forth.Effects.Proofs

variable {A N P W : Type} {rules : Rules A N P} {rel : PrimSpec A P W}
variable {c : Config A N P W} {r : Result A N P W}

theorem stepDispatch : Step rules rel c r ↔ (dispatch rules c).Allows rel r := by
  constructor
  · intro h
    cases h with
    | done | ret | lit | branch | underflow => rfl
    | call hd | unknown hd => simp [dispatch, hd, Dispatch.Allows]
    | primOk hp | primError hp => exact ⟨_, hp, rfl⟩
  · rcases c with ⟨⟨ws, s, ks⟩, w⟩
    intro h
    cases ws with
    | nil =>
      cases ks with
      | nil => exact h ▸ .done
      | cons k ks => exact h ▸ .ret
    | cons x ws =>
      cases x with
      | lit a => exact h ▸ .lit
      | call n =>
        cases hd : rules.dict n <;> simp only [dispatch, hd, Dispatch.Allows] at h
        · exact h ▸ .unknown hd
        · exact h ▸ .call hd
      | prim p =>
        obtain ⟨o, ho, rfl⟩ := h
        cases o with
        | ok st => exact .primOk ho
        | error _ _ => exact .primError ho
      | branch y n =>
        cases s with
        | nil => exact h ▸ .underflow
        | cons a s => exact h ▸ .branch

theorem stuckIff :
    Stuck rules rel c ↔ ∃ p rest, dispatch rules c = .request p rest ∧
      ∀ o, ¬ rel p rest.store o := by
  unfold Stuck
  simp only [stepDispatch]
  cases dispatch rules c <;> simp [Dispatch.Allows]
  grind

universe v
variable {m : Type → Type v} [Monad m] (O : Support m) (h : HandlerM m A P W)

theorem stepIff : Step rules (O.spec h) c r ↔ O.returns (stepM rules h c) r := by
  rw [stepDispatch, stepM]
  cases dispatch rules c with
  | step x => exact (O.pure_iff x r).symm
  | request p rest =>
    simp only [Dispatch.Allows, Support.spec, O.bind_iff, O.pure_iff]

end Silmaril.Calculi.Forth.Effects.Proofs
