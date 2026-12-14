module

public import Silmaril.Calculi.Forth.TypedInstitution.Open.Prefix
public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Adequacy.Solution

/-! # Closed premonoidal interpretations of recursive typed programs -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory Typed Premonoidal.Concrete

variable {T : Type} {X : Signature T} {k : Fragment} {i j o : Shape T}

noncomputable def Arrow.typing (p : Arrow k X i o) : HasType X.spec X.calls p.code i o :=
  Classical.choice p.typed

/-- A primitive implementation at every legal profile, with checked
bodies. The world and the dictionary can vary independently of public names. -/
structure Recursive (T : Type) (m : Type → Type) [Monad m] [LawfulMonad m] where
  sig : Signature T
  World : Type
  test : sig.alphabet.Atom → Bool
  definitions : Premonoidal.Recursive.Bodies sig.spec sig.calls sig.bodies
  ops : Prefix sig.spec (StateT World m)
  raw : Effects.HandlerM m sig.alphabet.Atom sig.alphabet.Op World
  realizes : Premonoidal.Recursive.Realizes raw ops

namespace Recursive

variable {m : Type → Type} [Monad m] [LawfulMonad m] (d : Recursive T m)

def rules : Effects.Rules d.sig.alphabet.Atom d.sig.alphabet.Name d.sig.alphabet.Op :=
  ⟨d.sig.bodies, d.test⟩

theorem encodes : Typed.Open.Encodes d.raw (handler d.ops) := by
  intro p i o hp x w
  rw [d.realizes p i o hp x w, ← bind_pure_comp]
  rfl

theorem coherent : Coherent (X := d.sig) d.test (handler d.ops) :=
  OpenSystem.encoded_coherent d.test d.encodes

abbrev layout := (stackLayout d.sig.spec).lift (J (StateT d.World m))

variable [Elgot.Iterate m] [Elgot.LawfulElgotMonad m]

/-- Iterate at the typed control points of the actual dictionary. -/
noncomputable def eval (a : Arrow .general d.sig i o) : d.layout.Arrow i o :=
  Premonoidal.Recursive.meaning d.rules d.definitions d.ops a.typing

/-- Independent of both the body certificates and the program certificate. -/
theorem eval_eq (a : Arrow .general d.sig i o)
    (b : Premonoidal.Recursive.Bodies d.sig.spec d.sig.calls d.sig.bodies)
    (p : HasType d.sig.spec d.sig.calls a.code i o) :
    d.eval a = Premonoidal.Recursive.meaning d.rules b d.ops p :=
  Premonoidal.Recursive.coherent d.rules d.definitions b d.realizes a.typing p

theorem eval_id (i : Shape T) : d.eval (.skip i) = 𝟙 (d.layout.obj i) :=
  (d.eval_eq (.skip i) d.definitions .nil).trans
    (Premonoidal.Recursive.meaning_code d.rules d.definitions d.realizes .nil)

theorem eval_seq (a : Arrow .general d.sig i j) (b : Arrow .general d.sig j o) :
    d.eval (a.seq b) = d.eval a ≫ d.eval b :=
  (d.eval_eq (a.seq b) d.definitions (a.typing.seq b.typing)).trans
    (Premonoidal.Recursive.meaning_seq d.rules d.definitions d.realizes a.typing b.typing)

noncomputable def semantics : Programs .general d.sig ⥤ K (StateT d.World m) where
  obj p := d.layout.obj p.shape
  map := d.eval
  map_id p := d.eval_id p.shape
  map_comp := d.eval_seq

theorem eval_frame (a : Arrow .general d.sig i o) (s : Shape T) :
    d.eval (a.frame s) = d.layout.frame s (d.eval a) :=
  (d.eval_eq (a.frame s) d.definitions (a.typing.frame s)).trans
    (Premonoidal.Recursive.meaning_frame d.rules d.definitions d.realizes a.typing s)

theorem eval_finite (a : Arrow .finite d.sig i o) :
    d.eval a.include = (Categorical.prefixModel d.test d.ops d.coherent).eval a :=
  Premonoidal.Recursive.meaning_finite d.rules d.definitions d.realizes a.include.typing a.expansion

theorem extends_finite : generalize d.sig ⋙ d.semantics =
    (Categorical.prefixModel d.test d.ops d.coherent).semantics :=
  Functor.hext (fun _ => rfl) (fun _ _ a => heq_of_eq (d.eval_finite a))

end Recursive
end Silmaril.Calculi.Forth.TypedInstitution
