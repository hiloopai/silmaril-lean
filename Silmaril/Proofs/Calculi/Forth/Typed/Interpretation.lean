module

public import Silmaril.Calculi.Forth.Typed.Interpretation.Defs
public import Silmaril.Calculi.Forth.Typed.Bounds.Thms
import Silmaril.Proofs.Calculi.Forth.Typed.Execute

/-! # Relating typed computations to untyped stores and finite executions -/

namespace Silmaril.Calculi.Forth.Typed.Proofs

open Effects Denotation

universe v
variable {A N P T W : Type} {S : Spec A P T} {d : Dictionary A N P}
variable {i o : Shape T} {ws : Code A N P} {m : Type → Type v} [Monad m]

variable (test : A → Bool) (h : HandlerM m A P W)

public theorem executeLower [LawfulMonad m] (k : Typed.Handler S (StateT W m))
    (agree : Open.Encodes h k) (f : Finite S d ws i o) (x : Stack S i) (w : W) :
    f.execute test h ⟨x.val, w⟩ = Open.lower (f.denote test k x) w := by
  induction f generalizing w with
  | skip => simp [Finite.execute, Finite.denote, Finite.fold, Open.algebra, kleisli, Open.lower]
  | lit a => simp [Finite.execute, Finite.denote, Finite.fold, Open.algebra, kleisli, Open.lower, Stack.push]
  | prim hp => exact agree _ _ _ hp x w
  | call _ _ ih => exact ih x w
  | seq f g ih ig =>
    change (f.execute test h ⟨x.val, w⟩ >>= after (g.execute test h)) =
      Open.lower (f.denote test k x >>= g.denote test k) w
    rw [ih, Open.lower, Open.lower, StateT.run_bind, bind_assoc, bind_assoc]
    congr 1
    funext ⟨y, v⟩
    rw [pure_bind]
    exact ig y v
  | branch _ y n iy ino =>
    obtain ⟨_, hx⟩ := x
    cases hx with
    | @cons _ a _ xs _ hs =>
      change (if test a then y.execute test h else n.execute test h) ⟨xs, w⟩ =
        Open.lower (if test a then y.denote test k ⟨xs, hs⟩ else n.denote test k ⟨xs, hs⟩) w
      split
      · exact iy ⟨xs, hs⟩ w
      · exact ino ⟨xs, hs⟩ w

variable (O : Support m)

public theorem lowerIff (u : StateT W m (Stack S o)) (w : W) (r : Reply A W) :
    O.returns (Open.lower u w) r ↔
      ∃ y : Stack S o, ∃ v, O.returns (u.run w) (y, v) ∧ r = .ok ⟨y.val, v⟩ := by
  rw [Open.lower, O.bind_iff]
  constructor
  · rintro ⟨⟨y, v⟩, hy, hr⟩
    exact ⟨y, v, hy, ((O.pure_iff _ _).mp hr).symm⟩
  · rintro ⟨y, v, hy, rfl⟩
    exact ⟨(y, v), hy, (O.pure_iff _ _).mpr rfl⟩

public theorem encodesSafe {k : Typed.Handler S (StateT W m)} (agree : Open.Encodes h k) :
    Open.Preserves S .safe (O.spec h) := by
  intro p _ _ hp s hs r hr
  change O.returns (h p s) r at hr
  rw [agree p _ _ hp ⟨s.stack, hs.1⟩ s.world] at hr
  obtain ⟨y, _, _, rfl⟩ := (lowerIff O _ _ _).mp hr
  exact ⟨y.property, trivial⟩

variable [LawfulMonad m] {rules : Rules A N P} (f : Finite S rules.dict ws i o)

public theorem resumeExecute (s : Store A W) {n : Nat} (hn : f.cost + 1 ≤ n)
    (resume : Config A N P W → m (Reply A W)) :
    (runM rules h n (.start ws s.stack s.world) >>= Sum.elim pure resume) =
      f.execute rules.test h s := by
  rw [runExecute f s n hn, bind_assoc]
  simp only [pure_bind, Sum.elim_inl, bind_pure]

public theorem uniqueExecute {U : Type} {S' : Spec A P U} {i' o' : Shape U}
    (g : Finite S' rules.dict ws i' o') :
    f.execute rules.test h = g.execute rules.test h := by
  funext st
  let resume : Config A N P W → m (Reply A W) := fun c => pure (.ok c.store)
  exact (resumeExecute h f st (Nat.le_max_left _ _) resume).symm.trans
    (resumeExecute h g st (Nat.le_max_right _ _) resume)

private theorem withinExecute (s : Store A W) (r : Reply A W) {n : Nat} (hn : f.cost + 1 ≤ n) :
    Within rules (O.spec h) n (.start ws s.stack s.world) (.inl r) ↔
      O.returns (f.execute rules.test h s) r := by
  rw [runM_iff, runExecute f s n hn, O.bind_iff]
  simp [O.pure_iff]

public theorem executeIff (s : Store A W) (r : Reply A W) :
    O.returns (f.execute rules.test h s) r ↔ Exec rules (O.spec h) (.start ws s.stack s.world) r := by
  constructor
  · intro hr
    obtain ⟨n, _, hn⟩ := (withinExecute h O f s r (Nat.le_refl _)).mpr hr
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact (withinExecute h O f s r (Nat.le_max_left _ n)).mp ⟨n, Nat.le_max_right _ _, hn⟩

end Silmaril.Calculi.Forth.Typed.Proofs
