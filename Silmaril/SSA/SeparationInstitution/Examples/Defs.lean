module

public import Silmaril.SSA.SeparationInstitution.MutexLogic.Thms
public import Silmaril.Logic.Separation.FirstOrder.Defs

/-! # A shared counter with a non-atomic increment -/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.Counter

open Silmaril.Logic.Separation.FirstOrder
open MutexLogic

abbrev heap := resource Nat
abbrev cell (n : Nat) : Store Nat := singleton 0 n

/-- Ownership of just slot zero, with unknown contents. -/
def owns : Set heap.carrier := Set.range cell

inductive PC where
  | read
  | write (old : Nat)
  | done

/-- A stale read really overwrites the newer value. The mutex is external. -/
def increment : Process heap Bool Unit where
  Control := PC
  start := .read
  exits c _ := c = .done
  fault c _ w := c ≠ .done ∧ w 0 = none
  step c s w c' t v :=
    match c, c' with
    | .read, .write n => w 0 = some n ∧ t = s ∧ v = w
    | .write n, .done => w 0 ≠ none ∧ t = s ∧ v = Function.update w 0 (some (n + 1))
    | _, _ => False

def guarded := Mutex.critical heap increment
def locked := guarded.forkJoin guarded
def unlocked := increment.forkJoin increment

abbrev finished : guarded.Control := .inr (.inr true)

abbrev signature : Signature vocabulary := ⟨⟨Unit⟩, Unit⟩
def model : Model semantics signature := ⟨heap, fun _ => owns, fun _ => increment⟩
def slot : Formula signature := .atom ()
def inc : Term signature := .name ()
def assumptions : Set (Sentence signature) :=
  {exclusive slot, judgment (bank slot) slot inc slot}

def program : Term signature := .app .forkJoin (critical inc) (critical inc)
def contract : Sentence signature := judgment (bank slot) .emp program .emp

/-- Interpret a single abstract call by two guarded increments. -/
def implementation : Translation signature signature := ⟨id, fun _ => program⟩

end Silmaril.SSA.SeparationInstitution.Counter
