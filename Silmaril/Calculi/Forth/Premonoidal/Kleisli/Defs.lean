module

public import Silmaril.Calculi.Forth.Premonoidal.Thms
public import Silmaril.Calculi.Forth.Premonoidal.Stack.Thms

/-! # Realizing typed Forth in the Kleisli category of an ordinary lawful monad -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Premonoidal
open Typed CategoryTheory CategoryTheory.Limits

namespace Concrete
abbrev K (m : Type → Type) [Monad m] [LawfulMonad m] := Kleisli (ofTypeMonad m)
abbrev J (m : Type → Type) [Monad m] [LawfulMonad m] :=
  Kleisli.Adjunction.toKleisli (ofTypeMonad m)

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- The selected categorical coproduct need not be definitionally a sum. -/
noncomputable def select {X Y : K m} (test : X.of → Bool) (y : Y.of) :
    X ⟶ Y ⨿ Y :=
  Kleisli.Hom.mk (↾(fun x => if test x then (coprod.inl : Y ⟶ Y ⨿ Y).of y
    else (coprod.inr : Y ⟶ Y ⨿ Y).of y))

variable {A P T : Type} (S : Spec A P T) (L : Layout T (Type))

/-- Prefix-only handlers. Shape preservation alone imposes no frame law. -/
structure Operations (m : Type → Type) where
  lit (a : A) : L.obj [S.lit a]
  prim (p : P) (e : Effect T) : S.prim p e → L.obj e.input → m (L.obj e.output)
  test (t : T) : S.flag t → L.obj [t] → Bool

variable {S L}

noncomputable def Operations.model (ops : Operations S L m) : Model S (L.lift (J m)) where
  lit a := (J m).map (↾(fun _ => ops.lit a))
  prim p e h := Kleisli.Hom.mk (↾(ops.prim p e h))
  test t h := select (ops.test t h) (L.empty.inv ())

/-- Use the very same predicate-indexed lists as the typed machine. -/
def stackLayout (S : Spec A P T) : Layout T (Type) where
  obj := Stack S
  empty := Equiv.toIso
    { toFun := fun _ => ()
      invFun := fun _ => Data.empty
      left_inv := fun x => (Data.eq_empty x).symm
      right_inv := fun _ => rfl }
  split i s := Equiv.toIso
    { toFun := Data.cut i s
      invFun := fun p => Data.append p.2 p.1
      left_inv := Data.append_cut
      right_inv := fun p => Data.cut_append p.2 p.1 }

abbrev Prefix (S : Spec A P T) (m : Type → Type) :=
  ∀ p (e : Effect T), S.prim p e → Stack S e.input → m (Stack S e.output)

/-- An ordinary handler formed by separating, then restoring, the untouched tail. -/
def handler (h : Prefix S m) : Handler S m
  | p, _, _, ⟨e, ok, s, .refl _, .refl _⟩, x =>
    let (ys, xs) := Data.cut e.input s x
    (fun zs => Data.append zs ys) <$> h p e ok xs

def operations (test : A → Bool) (h : Prefix S m) : Operations S (stackLayout S) m where
  lit a := Data.empty.push a
  prim := h
  test _ _ x := test (Stack.pop x).1.val

noncomputable def model (test : A → Bool) (h : Prefix S m) : Model S ((stackLayout S).lift (J m)) :=
  (operations test h).model

end Concrete
end Silmaril.Calculi.Forth.Premonoidal
