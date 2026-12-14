module

public import Silmaril.Calculi.Forth.Typed.Interpretation.Defs
public import Silmaril.Calculi.Forth.Typed.Bounds.Defs
public import Silmaril.Calculi.Forth.Effects.Thms

/-! # Realizing a finite fold in the bounded monadic interpreter -/

namespace Silmaril.Calculi.Forth.Typed.Proofs

open Effects Denotation

universe v
variable {A N P T W : Type} {S : Spec A P T} {i o : Shape T} {ws : Code A N P}
variable {m : Type → Type v} [Monad m] [LawfulMonad m]
variable {rules : Rules A N P} {h : HandlerM m A P W}

private def config (ws : Code A N P) (ks : List (Code A N P)) (s : Store A W) : Config A N P W :=
  ⟨⟨ws, s.stack, ks⟩, s.world⟩

private def finish (r : Reply A W) : m (Result A N P W) := pure (.inl r)

private theorem advance {c d : Config A N P W} (hd : dispatch rules c = .step (.inr d)) (n : Nat) :
    runM rules h (n + 1) c = runM rules h n d := by
  simp [runM, stepM, hd]

/-- A continuation that implements the same action at all larger budgets. -/
private def Stable (rules : Rules A N P) (h : HandlerM m A P W) (k : Code A N P)
    (ks : List (Code A N P)) (b : Nat) (g : Store A W → m (Reply A W)) : Prop :=
  ∀ s n, b ≤ n → runM rules h n (config k ks s) = g s >>= finish

private def Realizes (rules : Rules A N P) (h : HandlerM m A P W) (f : Finite S rules.dict ws i o) :=
  ∀ k ks b g, Stable rules h k ks b g →
    Stable rules h (ws ++ k) ks (f.cost + b) (fun s => f.execute rules.test h s >>= after g)

private theorem save {f : Finite S rules.dict ws i o} (ih : Realizes rules h f)
    {k ks b g} (hk : Stable rules h k ks b g) :
    Stable rules h ws (k :: ks) (f.cost + (b + 1)) (fun s => f.execute rules.test h s >>= after g) := by
  have ret : Stable rules h [] (k :: ks) (b + 1) g := by
    intro s n hn
    cases n with
    | zero => omega
    | succ n => exact (advance rfl n).trans (hk s n (by omega))
  simpa only [List.append_nil] using ih [] (k :: ks) (b + 1) g ret

private theorem chain (a : m (Reply A W)) (f g : Store A W → m (Reply A W)) :
    (a >>= after f >>= after g) = a >>= after (fun s => f s >>= after g) := by
  rw [bind_assoc]
  congr 1
  funext r
  cases r <;> simp [after]

private theorem realize (f : Finite S rules.dict ws i o) : Realizes rules h f := by
  induction f with
  | skip =>
    intro k ks b g hk s n hn
    simpa [Finite.execute, Finite.fold, Open.algebra, after] using hk s n (by simpa [Finite.cost] using hn)
  | seq f t ih it =>
    intro k ks b g hk s n hn
    rw [Finite.cost, Nat.add_assoc] at hn
    rw [List.append_assoc]
    change _ = ((f.execute rules.test h s >>= after (t.execute rules.test h)) >>= after g) >>= finish
    rw [chain]
    exact ih _ ks _ _ (it k ks b g hk) s n hn
  | lit a =>
    intro k ks b g hk s n hn
    rw [Finite.cost] at hn
    cases n with
    | zero => omega
    | succ n =>
      change _ = (pure (.ok ⟨a :: s.stack, s.world⟩) >>= after g) >>= finish
      rw [pure_bind]
      exact (advance rfl n).trans (hk ⟨a :: s.stack, s.world⟩ n (by omega))
  | @prim p _ _ _ =>
    intro k ks b g hk s n hn
    rw [Finite.cost] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [runM]
      change ((h p s >>= fun r => pure (resume (config k ks s) r)) >>= _) =
        (h p s >>= after g) >>= finish
      rw [bind_assoc, bind_assoc]
      congr 1
      funext r
      rw [pure_bind]
      cases r with
      | ok st => exact hk st n (by omega)
      | error _ _ => simp [resume, after, finish]
  | call found f ih =>
    intro k ks b g hk s n hn
    rw [Finite.cost] at hn
    cases n with
    | zero => omega
    | succ n =>
      exact (advance (by simp [config, dispatch, found]) n).trans (save ih hk s n (by omega))
  | branch _ y t iy it =>
    intro k ks b g hk s n hn
    rw [Finite.cost] at hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨xs, w⟩ := s
      cases xs with
      | nil => simp [runM, stepM, config, dispatch, Finite.execute, Finite.fold, Open.algebra, after, finish]
      | cons a xs =>
        change _ = ((if rules.test a then y.execute rules.test h else t.execute rules.test h)
          ⟨xs, w⟩ >>= after g) >>= finish
        cases ht : rules.test a
        · exact (advance (by simp [config, dispatch, ht]) n).trans (save it hk ⟨xs, w⟩ n (by omega))
        · exact (advance (by simp [config, dispatch, ht]) n).trans (save iy hk ⟨xs, w⟩ n (by omega))

public theorem runExecute (f : Finite S rules.dict ws i o) (s : Store A W) (n : Nat)
    (hn : f.cost + 1 ≤ n) :
    runM rules h n (.start ws s.stack s.world) = f.execute rules.test h s >>= fun r => pure (.inl r) := by
  have halt : Stable rules h [] [] 1 (fun st => pure (.ok st)) := by
    intro st k hk
    cases k with
    | zero => omega
    | succ _ => simp [runM, stepM, dispatch, config, finish]
  have endFrame : after (m := m) (fun st : Store A W => pure (.ok st)) = pure := by
    funext r
    cases r <;> rfl
  have hr := realize f [] [] 1 _ halt s n hn
  simp only [List.append_nil, endFrame, bind_pure] at hr
  exact hr

end Silmaril.Calculi.Forth.Typed.Proofs
