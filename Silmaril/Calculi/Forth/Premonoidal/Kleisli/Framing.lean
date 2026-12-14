module

public import Silmaril.Calculi.Forth.Premonoidal.Kleisli.Thms
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Kleisli.Framing

/-! # Framing typing derivations agrees with premonoidal whiskering -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Concrete
open Typed CategoryTheory Data

variable {A N P T : Type} {S : Spec A P T} {m : Type → Type} [Monad m] [LawfulMonad m]
  {i o s : Shape T} (test : A → Bool) (h : Prefix S m)
  {d : Dictionary A N P} {ws : Code A N P}

theorem handler_frame {p : P} (hp : PrimType S p i o) (x : Stack S i) (y : Stack S s) :
    handler h p (hp.frame s) (append x y) = (fun z => append z y) <$> handler h p hp x :=
  Proofs.handler_frame h hp x y

theorem denote_frame (p : Finite S d ws i o) (x : Stack S i) (y : Stack S s) :
    (p.frame s).denote test (handler h) (append x y) =
      (fun z => append z y) <$> p.denote test (handler h) x :=
  Proofs.denote_frame test h p x y

theorem frame_agreement (p : Finite S d ws i o) (s : Shape T) :
    (model test h).denote (p.frame s) =
      ((stackLayout S).lift (J m)).frame s ((model test h).denote p) :=
  Proofs.frame_agreement test h p s

end Silmaril.Calculi.Forth.Premonoidal.Concrete
