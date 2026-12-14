module

public import Silmaril.Calculi.Forth.Typed.Interpretation.Defs
public import Silmaril.Calculi.Forth.Typed.Bounds.Thms
import Silmaril.Proofs.Calculi.Forth.Typed.Execute
import Silmaril.Proofs.Calculi.Forth.Typed.Interpretation

/-! # Adequacy in ordinary monads -/

public section
namespace Silmaril.Calculi.Forth.Typed

open Effects

universe v
variable {A N P T W : Type} {S : Spec A P T} {i o : Shape T} {ws : Code A N P}
variable {m : Type → Type v} [Monad m]
variable {h : HandlerM m A P W} {k : Typed.Handler S (StateT W m)}

/-- Erasing typed primitive results enforces the fault-free shape
contract. There need not be any result in the base monad. -/
theorem Open.Encodes.preserves (agree : Open.Encodes h k) (O : Support m) :
    Open.Preserves S .safe (O.spec h) := Proofs.encodesSafe h O agree

variable [LawfulMonad m] {rules : Rules A N P}

/-- Equality of computations, including the order of effects and any
faulting store. Neither shape safety nor enabling is required. -/
theorem Finite.runM_eq_execute (f : Finite S rules.dict ws i o) (h : HandlerM m A P W)
    (s : Store A W) {n : Nat} (hn : f.cost + 1 ≤ n) :
    runM rules h n (.start ws s.stack s.world) = f.execute rules.test h s >>= fun r => pure (.inl r) :=
  Proofs.runExecute f s n hn

/-- Above the bound the choice of resumption is immaterial. -/
theorem Finite.resume_eq_execute (f : Finite S rules.dict ws i o) (h : HandlerM m A P W)
    (s : Store A W) {n : Nat} (hn : f.cost + 1 ≤ n) (resume : Config A N P W → m (Reply A W)) :
    (runM rules h n (.start ws s.stack s.world) >>= Sum.elim pure resume) = f.execute rules.test h s :=
  Proofs.resumeExecute h f s hn resume

/-- Any two finite certificates of the same code for the same dictionary
give the same raw action, even if their sort alphabets differ. -/
theorem Finite.execute_unique {U : Type} {S' : Spec A P U} {i' o' : Shape U} {d : Dictionary A N P}
    (f : Finite S d ws i o) (g : Finite S' d ws i' o') (test : A → Bool) (h : HandlerM m A P W) :
    f.execute test h = g.execute test h :=
  Proofs.uniqueExecute (rules := ⟨d, test⟩) h f g

theorem Finite.execute_lower {d : Dictionary A N P} (f : Finite S d ws i o) (test : A → Bool)
    (agree : Open.Encodes h k) (x : Stack S i) (w : W) :
    f.execute test h ⟨x.val, w⟩ = Open.lower (f.denote test k x) w :=
  Proofs.executeLower test h k agree f x w

/-- All and only finite terminal runs of the independent step relation.
The support laws concern pure and bind only. -/
theorem Finite.execute_iff (f : Finite S rules.dict ws i o) (O : Support m) (h : HandlerM m A P W)
    (s : Store A W) (r : Reply A W) :
    O.returns (f.execute rules.test h s) r ↔ Exec rules (O.spec h) (.start ws s.stack s.world) r :=
  Proofs.executeIff h O f s r

/-- On typed inputs, the relation returns exactly the typed fold's
possible stacks and worlds. In particular it never returns a fault. -/
theorem Finite.exec_iff_denote (f : Finite S rules.dict ws i o) (O : Support m)
    (agree : Open.Encodes h k) (x : Stack S i) (w : W) (r : Reply A W) :
    Exec rules (O.spec h) (.start ws x.val w) r ↔
      ∃ y : Stack S o, ∃ v, O.returns ((f.denote rules.test k x).run w) (y, v) ∧ r = .ok ⟨y.val, v⟩ := by
  rw [← f.execute_iff O h ⟨x.val, w⟩, f.execute_lower rules.test agree]
  exact Proofs.lowerIff O _ _ _

/-- An enabled implementation suffices for existence in the typed
ordinary monad, without deterministic or finite-branching assumptions. -/
theorem Finite.denote_returns (f : Finite S rules.dict ws i o) (O : Support m)
    (agree : Open.Encodes h k) (he : Open.Enabled S .safe (O.spec h)) (x : Stack S i) (w : W) :
    ∃ y v, O.returns ((f.denote rules.test k x).run w) (y, v) := by
  obtain ⟨r, hr⟩ := (f.bounded (agree.preserves O) ⟨x.val, w⟩ ⟨x.property, trivial⟩).exec he
  obtain ⟨y, v, hy, _⟩ := (f.exec_iff_denote O agree x w r).mp hr
  exact ⟨y, v, hy⟩

end Silmaril.Calculi.Forth.Typed
