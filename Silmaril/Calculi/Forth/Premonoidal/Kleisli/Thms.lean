module

public import Silmaril.Calculi.Forth.Premonoidal.Kleisli.Defs
public import Silmaril.Calculi.Forth.Typed.Thms
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Kleisli.Agreement

/-! # Agreement of the categorical fold with monadic and operational Forth -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Concrete
open Typed CategoryTheory

variable {A N P T : Type} {S : Spec A P T} {m : Type → Type} [Monad m] [LawfulMonad m]
  {i o : Shape T} (test : A → Bool) (h : Prefix S m)
  {d : Dictionary A N P} {ws : Code A N P}

/-- The frame is restored on each result of the computation. -/
theorem frame_append (s : Shape T) (f : ((stackLayout S).lift (J m)).Arrow i o)
    (x : Stack S i) (y : Stack S s) :
    (((stackLayout S).lift (J m)).frame s f).of (Data.append x y) =
      (fun z => Data.append z y) <$> (show m (Stack S o) from f.of x) :=
  Proofs.frame_append s f x y

theorem branch_pop {t : T} (ok : S.flag t)
    (f g : ((stackLayout S).lift (J m)).Arrow i o) (x : Stack S (t :: i)) :
    ((model test h).algebra.branch ok f g).of x =
      if test x.pop.1.val then f.of x.pop.2 else g.of x.pop.2 :=
  Proofs.branch_pop test h ok f g x

theorem agreement (p : Finite S d ws i o) (x : Stack S i) :
    ((model test h).denote p).of x = p.denote test (handler h) x :=
  Proofs.agreement test h p x

variable {M : Machine A N P} {g : Prefix S Id}

/-- Only primitive behavior is assumed. The independent machine uses
its own lookup, control stack and steps, and cannot fault on this input. -/
theorem eval_iff (p : Finite S M.dict ws i o) (hm : Models M (handler g))
    (x : Stack S i) (r : Outcome A) :
    Eval M ⟨ws, x.val, []⟩ r ↔ r = .ok (((model M.test g).denote p).of x : Stack S o).val := by
  rw [agreement]
  exact p.eval_iff hm x

theorem run_iff (p : Finite S M.dict ws i o) (hm : Models M (handler g))
    (x : Stack S i) (r : Outcome A) :
    (∃ fuel, M.run fuel ⟨ws, x.val, []⟩ = some r) ↔
      r = .ok (((model M.test g).denote p).of x : Stack S o).val :=
  eval_iff_run.symm.trans (eval_iff p hm x r)

end Silmaril.Calculi.Forth.Premonoidal.Concrete
