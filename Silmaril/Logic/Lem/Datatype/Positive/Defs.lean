module

public import Silmaril.Logic.Lem.Datatype.Model.Thms

/-! # Parameter positions of an earlier regular datatype -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive
open Core

variable {H : Header} {G : Group H} {s : Field H}

/-- Uniform polynomial signatures. Every external slot is the type
parameter itself. Member references, pairs and lists are structural. -/
def uniform : Field H → Bool
  | .atom a => a.val.param?.isSome
  | .member _ => true
  | .prod x y => uniform x && uniform y
  | .list x => uniform x

abbrev Uniform (G : Group H) := ∀ i c j, uniform (G.field i c j) = true

/-- Paths to the parameter leaves of a shape. -/
def Pos : {s : Field H} → G.Seed s → Type
  | _, .atom .. => Unit
  | _, .node _ _ xs => Σ j, Pos (xs j)
  | _, .pair x y => Pos x ⊕ Pos y
  | _, .many _ xs => Σ j, Pos (xs j)

def positions : {s : Field H} → (t : G.Seed s) → List (Pos t)
  | _, .atom .. => [()]
  | _, .node _ _ xs => (List.finRange _).flatMap fun j => (positions (xs j)).map (Sigma.mk j)
  | _, .pair x y => (positions x).map Sum.inl ++ (positions y).map Sum.inr
  | _, .many _ xs => (List.finRange _).flatMap fun j => (positions (xs j)).map (Sigma.mk j)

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

def split : {s : Field H} → G.Tree V s → uniform s → Layer G s A
  | _, .atom a x, h => .atom a (cast (param a h) x)
  | _, .node i c xs, _ => .node i c (fun j => split (xs j) (ok i c j))
  | _, .pair x y, h => .pair (split x (Bool.and_eq_true_iff.mp h).1) (split y (Bool.and_eq_true_iff.mp h).2)
  | _, .many n xs, h => .many n (fun j => split (xs j) h)

def fill : {s : Field H} → (t : G.Seed s) → (Pos t → A) → uniform s → G.Tree V s
  | _, .atom a _, xs, h => .atom a (cast (param a h).symm (xs ()))
  | _, .node i c ts, xs, _ => .node i c (fun j => fill (ts j) (fun p => xs ⟨j, p⟩) (ok i c j))
  | _, .pair t u, xs, h => .pair (fill t (xs ∘ Sum.inl) (Bool.and_eq_true_iff.mp h).1)
      (fill u (xs ∘ Sum.inr) (Bool.and_eq_true_iff.mp h).2)
  | _, .many n ts, xs, h => .many n (fun j => fill (ts j) (fun p => xs ⟨j, p⟩) h)

end Silmaril.Logic.Lem.Datatype.Positive
