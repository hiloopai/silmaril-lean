module

public import Silmaril.Logic.Lem.Indreln.Examples.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Defs

/-! # An explicit total mode for the two Peano blocks

The second input selects the clause and supplies the predecessor.
In mulN the recursive call binds p, then the earlier addition binds q.
Only the recursive child belongs to the multiplication witness.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Examples.Arithmetic

open Core Generation

attribute [local instance] Peano.types

def addition (a : Nat) : Nat → Nat × Witness Peano.types Fin.elim0 add 0
  | 0 => (a, .node (B := add) ⟨0, by decide⟩ (fun _ => a) (fun j => j.elim0))
  | b+1 =>
    let (p, w) := addition a b
    (p+1, .node (B := add) ⟨1, by decide⟩ (triple a b p) (Fin.cases w (fun j => j.elim0)))

def multiplication (a : Nat) : Nat → Nat × Witness Peano.types Fin.elim0 mul 0
  | 0 => (0, .node (B := mul) ⟨0, by decide⟩ (fun _ => a) (fun j => j.elim0))
  | b+1 =>
    let (p, w) := multiplication a b
    let q := (addition p a).1
    (q, .node (B := mul) ⟨1, by decide⟩ (Fin.cases a (triple b p q)) (Fin.cases w (fun j => j.elim0)))

/-- Equality for the specified Peano interpretation only. -/
@[instance_reducible] def eqs : EqualArgs Peano.types ternary Fin.elim0 :=
  fun _ (x y : Fin 3 → Nat) => decidable_of_iff (∀ j, x j = y j) funext_iff.symm

/-- Earlier addition is used as a Boolean test by the second block. -/
def addModel : @Model Peano.types (declarations ternary)
  | _, .rel _, _ => fun (a b c : Nat) => (addition a b).1 == c

def runtime : @Model Peano.types withAdd := Peano.model.sum addModel

end Silmaril.Logic.Lem.Indreln.Examples.Arithmetic
