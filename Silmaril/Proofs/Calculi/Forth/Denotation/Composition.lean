module

public import Silmaril.Calculi.Forth.Denotation.Defs
public import Silmaril.Calculi.Forth.Denotation.Instructions.Thms
public import Silmaril.Semantics.Elgot.Transfer.Thms

/-! # Factoring a Forth computation at a return frame -/

public section
namespace Silmaril.Calculi.Forth.Denotation.Proofs

open Effects Elgot

universe v
variable {A N P W : Type} {m : Type → Type v} [Monad m] [LawfulMonad m]
variable (rules : Rules A N P) (h : HandlerM m A P W)

private def leave (ws : Code A N P) (ks : List (Code A N P)) : Reply A W → Result A N P W
  | .ok st => .inr ⟨⟨ws, st.stack, ks⟩, st.world⟩
  | .error e st => .inl (.error e st)

private theorem save_square (ws : Code A N P) (ks : List (Code A N P)) (c : Config A N P W) :
    stepM rules h (save c (ws :: ks)) = stepM rules h c >>=
      pure ∘ Sum.elim (leave ws ks) (fun d => .inr (save d (ws :: ks))) := by
  rcases c with ⟨⟨words, s, frames⟩, w⟩
  cases words with
  | nil => cases frames <;> simp [stepM, dispatch, save, leave]
  | cons word tail =>
    cases word with
    | lit a => simp [stepM, dispatch, save]
    | call n => cases hd : rules.dict n <;> simp [stepM, dispatch, hd, save, leave]
    | branch y n => cases s <;> simp [stepM, dispatch, save, leave]
    | prim p =>
      simp only [stepM, dispatch, save, Config.store, bind_assoc, pure_bind, Function.comp_apply]
      apply bind_congr
      intro r
      cases r <;> rfl

variable [Iterate m] [LawfulElgotMonad m]

theorem denote_save (c : Config A N P W) (ws : Code A N P) (ks : List (Code A N P)) :
    denote rules h (save c (ws :: ks)) =
      denote rules h c >>= after (fun st => denote rules h ⟨⟨ws, st.stack, ks⟩, st.world⟩) := by
  refine (iter_transfer (stepM rules h) (stepM rules h) (fun d => save d (ws :: ks))
    (leave ws ks) (save_square rules h ws ks) c).trans ?_
  apply bind_congr
  intro r
  cases r <;> rfl

theorem unfold_config (c : Config A N P W) :
    denote rules h c = stepM rules h c >>= Sum.elim pure (denote rules h) :=
  congrFun (LawfulElgotMonad.fixpoint (stepM rules h)) c

theorem runM_denote (n : Nat) (c : Config A N P W) :
    (runM rules h n c >>= Sum.elim pure (denote rules h)) = denote rules h c := by
  induction n generalizing c with
  | zero => simp [runM]
  | succ n ih =>
    rw [runM, bind_assoc, unfold_config rules h c]
    apply bind_congr
    intro r
    cases r <;> simp [ih]

theorem code_nil (st : Store A W) : code rules h [] st = pure (.ok st) := by
  rw [code, unfold_config]
  exact pure_bind _ _

private theorem after_nil : after (code rules h []) = pure := by
  funext r
  cases r <;> simp [after, code_nil]

theorem code_lit (a : A) (ws : Code A N P) (st : Store A W) :
    code rules h (.lit a :: ws) st = code rules h ws { st with stack := a :: st.stack } := by
  rw [code, unfold_config]
  exact pure_bind _ _

theorem code_prim (p : P) (ws : Code A N P) (st : Store A W) :
    code rules h (.prim p :: ws) st = h p st >>= after (code rules h ws) := by
  rw [code, unfold_config]
  simp only [Config.start, stepM, dispatch, Config.store, bind_assoc, pure_bind]
  apply bind_congr
  intro r
  cases r <;> rfl

theorem code_call (n : N) (ws : Code A N P) (st : Store A W) :
    code rules h (.call n :: ws) st = match rules.dict n with
      | none => pure (.error .unknown st)
      | some body => code rules h body st >>= after (code rules h ws) := by
  rw [code, unfold_config]
  cases hd : rules.dict n with
  | none => simp [Config.start, stepM, dispatch, hd]
  | some b =>
    simp only [Config.start, stepM, dispatch, hd, pure_bind, Sum.elim_inr]
    exact denote_save rules h (.start b st.stack st.world) ws []

theorem code_branch (y n : N) (ws : Code A N P) (st : Store A W) :
    code rules h (.branch y n :: ws) st = match st.stack with
      | [] => pure (.error .underflow st)
      | a :: s => calls rules h (if rules.test a then y else n) { st with stack := s } >>=
          after (code rules h ws) := by
  rw [code, unfold_config]
  rcases st with ⟨_ | ⟨a, s⟩, w⟩
  · exact pure_bind _ _
  · simp only [Config.start, stepM, dispatch, pure_bind, Sum.elim_inr]
    exact denote_save rules h (.start [.call (if rules.test a then y else n)] s w) ws []

theorem calls_unfold (n : N) (st : Store A W) :
    calls rules h n st = match rules.dict n with
      | none => pure (.error .unknown st)
      | some b => code rules h b st := by
  rw [calls, code_call, after_nil]
  cases rules.dict n <;> simp

private theorem word_step (word : Word A N P) (ws : Code A N P) (st : Store A W) :
    code rules h (word :: ws) st =
      instruction rules.test h (calls rules h) word st >>= after (code rules h ws) := by
  cases word with
  | lit a => simp [instruction, code_lit, after]
  | prim p => exact code_prim rules h p ws st
  | call n =>
    rw [code_call, instruction, calls_unfold]
    cases rules.dict n <;> simp [after]
  | branch y n =>
    rw [code_branch]
    rcases st with ⟨_ | ⟨a, s⟩, w⟩ <;> simp [instruction, after]

theorem code_block (ws : Code A N P) :
    code rules h ws = block rules.test h (calls rules h) ws := by
  induction ws with
  | nil => exact funext (code_nil rules h)
  | cons x xs ih =>
    funext st
    rw [word_step, ih, block]

end Silmaril.Calculi.Forth.Denotation.Proofs
