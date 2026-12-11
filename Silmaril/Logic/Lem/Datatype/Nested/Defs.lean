module

public import Silmaril.Logic.Lem.Datatype.Model.Thms

/-! # Unary algebraic datatypes with iterated self-applications -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested

/-- Each constructor slot requests a natural number of applications
of the declared type constructor to its single type argument. -/
structure Layout where
  count : Nat
  arity : Fin count → Nat
  depth : (c : Fin count) → Fin (arity c) → Nat

variable (L : Layout) (A : Type)

/-- Level zero contains the original argument. At positive level a
slot of depth d replaces one outer application by d applications. -/
inductive Tree : Nat → Type
  | value (a : A) : Tree 0
  | node {n : Nat} (c : Fin L.count) (xs : (j : Fin (L.arity c)) → Tree (L.depth c j + n)) : Tree (n + 1)

abbrev Layer := Tree L A 1

namespace Tree
variable {L A}

/-- Substitute a level-one tree at each leaf of the outer tree. -/
def join : {n : Nat} → Tree L (Layer L A) n → Tree L A (n+1)
  | _, .value x => x
  | _, .node c xs => .node c (fun j => join (xs j))

def Shift (L : Layout) (A : Type) : Nat → Type
  | 0 => A
  | n+1 => Tree L (Layer L A) n

/-- Cut at the first level-one subtree on each path. It becomes
a value of the new argument type. Structural recursion allows
the level itself to grow along edges. -/
def cutAt : {n : Nat} → Tree L A n → Shift L A n
  | _, .value a => a
  | _, .node (n := 0) c xs => Tree.value (Tree.node c xs)
  | _, .node (n := n+1) c xs => Tree.node (n := n) c (fun j => cutAt (xs j))

def cut {n : Nat} (x : Tree L A (n+1)) : Tree L (Layer L A) n := cutAt x

def joinAt : (n : Nat) → Shift L A n → Tree L A n
  | 0, x => .value x
  | _+1, x => join x

end Tree
end Silmaril.Logic.Lem.Datatype.Nested
