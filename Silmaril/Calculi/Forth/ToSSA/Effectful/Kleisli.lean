module

public import Silmaril.Calculi.Forth.ToSSA.Effectful.Thms
public import Silmaril.Calculi.Forth.ToSSA.Kleisli

/-! # From the premonoidal prefix arrow to the unbounded Forth computation -/

public section
namespace Silmaril.Calculi.Forth.ToSSA.Effectful

open Typed Effects Isotope Premonoidal Elgot

variable {A N P T W E : Type} {S : Spec A P T} {m : Type → Type}
  [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
  {rules : Rules A N P} {ws : Code A N P} {i o s : Shape T}
  {h : HandlerM m A P W} {report : Fault → Store A W → E}

/-- The original code on the extended stack agrees with evaluating
the premonoidal Kleisli arrow on the prefix and reattaching the suffix
on success. The compiled term in `code_frame` realizes both sides. -/
theorem kleisli_code_frame (f : Finite S rules.dict ws i o)
    (p : Concrete.Prefix S (StateT W (ExceptT E m))) (agree : Encodes report h (Concrete.handler p))
    (x : Stack S i) (y : Stack S s) (w : W) :
    observe report <$> Denotation.code rules h ws ⟨x.val ++ y.val, w⟩ =
      (((fun z => encode (Data.append z y)) <$> (show StateT W (ExceptT E m) (Stack S o) from
        ((Concrete.model rules.test p).denote f).of x)).run w).run := by
  classical
  let bad : StateT W (ExceptT E m) (Value A) := pure .unit
  rw [← code_frame bad f agree (assignment_compatible _ p bad) x w y,
    execute_frame bad f (assignment_compatible _ p bad), Concrete.agreement]

end Silmaril.Calculi.Forth.ToSSA.Effectful
