module

public import Init.Data.List.OfFn
public import Init.Data.Vector.OfFn

/-! Finite Boolean relations and nonempty closure by vertex elimination. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.Cat

abbrev Matrix (n : Nat) := Fin n → Fin n → Bool

abbrev Matrix.Holds {n : Nat} (r : Matrix n) (a b : Fin n) : Prop := r a b = true

def vertices (n : Nat) : List (Fin n) := List.ofFn id

/-- Snapshot a matrix so subsequent queries do not recompute its entries. -/
def tabulate {n : Nat} (r : Matrix n) : Matrix n :=
  let rows := Vector.ofFn (fun a => Vector.ofFn (r a))
  fun a b => rows[a.val][b.val]

def Matrix.through {n : Nat} (r : Matrix n) (k : Fin n) : Matrix n :=
  fun a b => r a b || (r a k && r k b)

def Matrix.closeThrough {n : Nat} (r : Matrix n) : List (Fin n) → Matrix n
  | [] => tabulate r
  | k :: ks => tabulate ((r.closeThrough ks).through k)

/-- Nonempty paths; the diagonal is not seeded with identity. -/
def Matrix.plus {n : Nat} (r : Matrix n) : Matrix n := r.closeThrough (vertices n)

def Matrix.acyclic {n : Nat} (r : Matrix n) : Bool :=
  let closed := r.plus
  (vertices n).all fun a => !(closed a a)

end Silmaril.Cerberus.Bmc.Cat
