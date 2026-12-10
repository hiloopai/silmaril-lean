module

public import Silmaril.Calculi.Forsp.Interaction

public section
namespace Silmaril.Calculi.Forsp.Proofs

variable {S D P E K W : Type} {m : Type → Type}
variable [DecidableEq S] [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]
variable (rules : Rules S W)

theorem runId (f : Handler S D P E K W) (n : Nat) (c : Config S D P E K W) :
    Id.run (runM rules f n c) = run rules f n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have hs : stepM rules f c = step rules f c := by
      unfold stepM step
      cases dispatch rules c <;> rfl
    rw [runM, run, hs]
    cases step rules f c with
    | more => exact ih _
    | done | error => rfl

variable [Monad m] [LawfulMonad m] (h : HandlerM m S D P E K W)

theorem interactionRun (n : Nat) (r : Result S D P E K W) :
    (interact rules n r).handle h = match r with
      | .more c => runM rules h n c
      | .done st => pure (.done st)
      | .error e st => pure (.error e st) := by
  induction n generalizing r with
  | zero => cases r <;> rfl
  | succ n ih =>
    cases r with
    | done | error => rfl
    | more c =>
      simp only [interact, runM, stepM]
      cases dispatch rules c with
      | inl r => simp only [pure_bind, ih]; rfl
      | inr req =>
        cases req
        simp only [Interaction.handle, bind_assoc, pure_bind, ih]
        rfl

theorem runMAdd (i j : Nat) (c : Config S D P E K W) :
    runM rules h (i + j) c = (runM rules h i c >>= continueM rules h j) := by
  induction i generalizing c with
  | zero => simp [runM, continueM]
  | succ i ih =>
    rw [Nat.succ_add, runM, runM, bind_assoc]
    apply congrArg (Bind.bind (stepM rules h c))
    funext r
    cases r with
    | more => exact ih _
    | done | error => simp [continueM]

end Silmaril.Calculi.Forsp.Proofs
