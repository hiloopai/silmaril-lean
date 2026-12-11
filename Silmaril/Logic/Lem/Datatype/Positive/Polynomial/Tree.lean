module

public import Silmaril.Logic.Lem.Datatype.Positive.Polynomial.Defs

/-! # Lifting a family of containers through a regular simultaneous tree -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Polynomial
variable {H : Header} {G : Group H} {s : Field H}

def valid (test : H.Atom → Bool) : Field H → Bool
  | .atom a => test a
  | .member _ => true
  | .prod x y => valid test x && valid test y
  | .list x => valid test x

abbrev Valid (G : Group H) (test : H.Atom → Bool) := ∀ i c j, valid test (G.field i c j) = true

variable (C : H.Atom → Container)

def paths : {s : Field H} → G.Tree (fun a => (C a).Shape) s → Paths
  | _, .atom a x => (C a).paths x
  | _, .node _ _ xs => .many _ fun j => paths (xs j)
  | _, .pair x y => .pair (paths x) (paths y)
  | _, .many n xs => .many n fun j => paths (xs j)

def tree (G : Group H) (s : Field H) : Container :=
  ⟨G.Tree (fun a => (C a).Shape) s, paths C⟩

abbrev Layer (G : Group H) (s : Field H) (A : Type) := (tree C G s).Applied A

variable {A B : Type}
namespace Layer

def atom (a : H.Atom) (x : (C a).Applied A) : Layer C G (.atom a) A := ⟨.atom a x.1, x.2⟩

def node (i : H.Index) (c : G.Tag i) (xs : (j : G.Slot i c) → Layer C G (G.field i c j) A) :
    Layer C G (.member i) A :=
  ⟨.node i c (fun j => (xs j).1), fun p => (xs p.1).2 p.2⟩

def pair {r} (x : Layer C G s A) (y : Layer C G r A) : Layer C G (.prod s r) A :=
  ⟨.pair x.1 y.1, Sum.elim x.2 y.2⟩

def many (n : Nat) (xs : Fin n → Layer C G s A) : Layer C G (.list s) A :=
  ⟨.many n (fun j => (xs j).1), fun p => (xs p.1).2 p.2⟩

end Layer

variable {test : H.Atom → Bool} {V : H.Atom → Type}
    (ok : Valid G test) (leaf : ∀ a, test a → V a ≃ (C a).Applied A)

def split : {s : Field H} → G.Tree V s → valid test s → Layer C G s A
  | _, .atom a x, h => Layer.atom C a (leaf a h x)
  | _, .node i c xs, _ => Layer.node C i c (fun j => split (xs j) (ok i c j))
  | _, .pair x y, h => Layer.pair C (split x (Bool.and_eq_true_iff.mp h).1) (split y (Bool.and_eq_true_iff.mp h).2)
  | _, .many n xs, h => Layer.many C n (fun j => split (xs j) h)

def fill : {s : Field H} → (t : G.Tree (fun a => (C a).Shape) s) →
    ((paths C t).Index → A) → valid test s → G.Tree V s
  | _, .atom a v, xs, h => .atom a ((leaf a h).symm ⟨v, xs⟩)
  | _, .node i c ts, xs, _ => .node i c (fun j => fill (ts j) (fun p => xs ⟨j, p⟩) (ok i c j))
  | _, .pair t u, xs, h => .pair (fill t (xs ∘ Sum.inl) (Bool.and_eq_true_iff.mp h).1)
      (fill u (xs ∘ Sum.inr) (Bool.and_eq_true_iff.mp h).2)
  | _, .many n ts, xs, h => .many n fun j => fill (ts j) (fun p => xs ⟨j, p⟩) h

end Silmaril.Logic.Lem.Datatype.Positive.Polynomial
