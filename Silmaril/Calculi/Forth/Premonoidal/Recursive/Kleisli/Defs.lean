module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Thms
public import Silmaril.Calculi.Forth.Premonoidal.Kleisli.Framing

/-! # A dependent sum of typed stacks as a Kleisli control space -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive
open Typed Concrete CategoryTheory CategoryTheory.Limits

variable {A N P T : Type} (S : Spec A P T) (sig : Signatures N T) (o : Shape T)

abbrev Live := Σ q : Point S sig o, Stack S q.input

variable (m : Type → Type) [Monad m] [LawfulMonad m]

def space : Space S sig ((stackLayout S).lift (J m)) o :=
  Cofan.mk ((J m).obj (Live S sig o))
    (fun q => (J m).map (↾(fun x : Stack S q.input => (⟨q, x⟩ : Live S sig o))))

variable {S sig o m}

def dispatch (Y : Space S sig ((stackLayout S).lift (J m)) o) :
    (space S sig o m).pt ⟶ Y.pt :=
  Kleisli.Hom.mk (↾(fun z : Live S sig o => (Y.inj z.1).of z.2))

abbrev Result (S : Spec A P T) (sig : Signatures N T) (o : Shape T) :=
  Stack S o ⊕ Live S sig o

def finish : ((stackLayout S).lift (J m)).obj o ⟶ (J m).obj (Result S sig o) :=
  (J m).map (↾Sum.inl)

def jump (q : Point S sig o) :
    Entry ((stackLayout S).lift (J m)) q ⟶ (J m).obj (Result S sig o) :=
  (J m).map (↾(fun x => Sum.inr ⟨q, x⟩))

variable {d : Dictionary A N P} (M : Model S ((stackLayout S).lift (J m)))
  (b : Bodies S sig d)

/-- Read the compiled row in explicit sum coordinates. -/
noncomputable def next (z : Live S sig o) : m (Result S sig o) :=
  (row M b finish jump z.1).of z.2

end Silmaril.Calculi.Forth.Premonoidal.Recursive
