module

public import Silmaril.Proofs.Calculi.Forth.Effects.Dispatch

public section

namespace Silmaril.Calculi.Forth.Effects.Proofs

variable {A N P W : Type} {rules : Rules A N P} {rel : PrimSpec A P W}
variable {c d : Config A N P W} {r : Result A N P W} {i j n : Nat}

theorem append (h : Runs rules rel i c (.inr d)) (g : Runs rules rel j d r) :
    Runs rules rel (i + j) c r := by
  induction i generalizing c with
  | zero => cases h; simpa using g
  | succ i ih =>
    cases h with
    | step hs hr => simpa [Nat.succ_add] using Runs.step hs (ih hr)

theorem withinZero : Within rules rel 0 c r ↔ .inr c = r := by
  constructor
  · cases r with
    | inl o =>
      rintro ⟨k, hk, hr⟩
      have : k = 0 := by omega
      subst k; cases hr
    | inr d => intro h; cases h; rfl
  · rintro rfl; exact .zero

theorem withinSucc : Within rules rel (n + 1) c r ↔
    (∃ o, Step rules rel c (.inl o) ∧ .inl o = r) ∨
    (∃ d, Step rules rel c (.inr d) ∧ Within rules rel n d r) := by
  constructor
  · cases r with
    | inl o =>
      rintro ⟨k, hk, hr⟩
      cases hr with
      | halt h => exact .inl ⟨o, h, rfl⟩
      | step h g => exact .inr ⟨_, h, _, Nat.le_of_succ_le_succ hk, g⟩
    | inr d =>
      intro h
      cases h with
      | step hs hr => exact .inr ⟨_, hs, hr⟩
  · rintro (⟨_, h, rfl⟩ | ⟨d, h, g⟩)
    · exact ⟨1, by omega, .halt h⟩
    · cases r with
      | inl o =>
        obtain ⟨k, hk, hr⟩ := g
        exact ⟨k + 1, by omega, .step h hr⟩
      | inr d => exact .step h g

universe v
variable {m : Type → Type v} [Monad m] (O : Support m) (h : HandlerM m A P W)

theorem runIff : Within rules (O.spec h) n c r ↔ O.returns (runM rules h n c) r := by
  induction n generalizing c with
  | zero => rw [withinZero, runM, O.pure_iff]
  | succ n ih =>
    rw [withinSucc, runM, O.bind_iff]
    constructor
    · rintro (⟨o, hs, he⟩ | ⟨d, hs, hr⟩)
      · exact ⟨.inl o, (stepIff O h).mp hs, (O.pure_iff _ _).mpr he⟩
      · exact ⟨.inr d, (stepIff O h).mp hs, ih.mp hr⟩
    · rintro ⟨o | d, hs, hr⟩
      · exact .inl ⟨o, (stepIff O h).mpr hs, (O.pure_iff _ _).mp hr⟩
      · exact .inr ⟨d, (stepIff O h).mpr hs, ih.mpr hr⟩

theorem runAdd [LawfulMonad m] (i j : Nat) (c : Config A N P W) :
    runM rules h (i + j) c = (runM rules h i c >>= fun
      | .inl o => pure (.inl o)
      | .inr d => runM rules h j d) := by
  induction i generalizing c with
  | zero => simp [runM]
  | succ i ih =>
    rw [Nat.succ_add, runM, runM, bind_assoc]
    congr 1
    funext r
    cases r <;> simp [ih]

end Silmaril.Calculi.Forth.Effects.Proofs
