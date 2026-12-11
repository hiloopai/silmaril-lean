module

public import Silmaril.Logic.Lem.Datatype.Positive.Polynomial.Tree

/-! # Parameter positions of an earlier regular datatype -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive
open Core

variable {H : Header} {G : Group H} {s : Field H}

/-- Uniform polynomial signatures. Every external slot is the type
parameter itself. Member references, pairs and lists are structural. -/
def uniform : Field H → Bool := Polynomial.valid (fun a => a.val.param?.isSome)
abbrev Uniform (G : Group H) := ∀ i c j, uniform (G.field i c j) = true

abbrev holes (_ : H.Atom) := Polynomial.Container.param

/-- In a uniform group every external leaf is a hole. -/
def Pos (t : G.Seed s) := (Polynomial.paths holes t).Index

def positions (t : G.Seed s) : List (Pos t) := (Polynomial.paths holes t).enum

/-- A value of the wrapper is determined by its shape and one value
of the type argument per position. The argument may be empty. -/
abbrev Layer (G : Group H) (s : Field H) (A : Type) := Σ t : G.Seed s, Pos t → A

namespace Layer
variable {A B : Type}

def map (f : A → B) (x : Layer G s A) : Layer G s B := ⟨x.1, fun j => f (x.2 j)⟩

def atom (a : H.Atom) (x : A) : Layer G (.atom a) A := ⟨.atom a (), fun _ => x⟩

def node (i : H.Index) (c : G.Tag i) (xs : (j : G.Slot i c) → Layer G (G.field i c j) A) :
    Layer G (.member i) A :=
  ⟨.node i c (fun j => (xs j).1), fun p => (xs p.1).2 p.2⟩

def pair {r} (x : Layer G s A) (y : Layer G r A) : Layer G (.prod s r) A :=
  ⟨.pair x.1 y.1, Sum.elim x.2 y.2⟩

def many (n : Nat) (xs : Fin n → Layer G s A) : Layer G (.list s) A :=
  ⟨.many n (fun j => (xs j).1), fun p => (xs p.1).2 p.2⟩

end Layer

variable {V : H.Atom → Type} {A : Type}
  (ok : Uniform G) (param : ∀ a, uniform (.atom a) → V a = A)

def asHole (a : H.Atom) (h : uniform (.atom a)) : V a ≃ (holes a).Applied A :=
  (Equiv.cast (param a h)).trans Polynomial.Container.paramEquiv

def split (t : G.Tree V s) (h : uniform s) : Layer G s A :=
  Polynomial.split holes ok (asHole param) t h

def fill (t : G.Seed s) (xs : Pos t → A) (h : uniform s) : G.Tree V s :=
  Polynomial.fill holes ok (asHole param) t xs h

end Silmaril.Logic.Lem.Datatype.Positive
