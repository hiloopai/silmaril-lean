module

public import Silmaril.Calculi.Forth.ToSSA.Assignment
public import Silmaril.Calculi.Forth.ToSSA.Effectful.Defs
public import Silmaril.Calculi.Forth.Premonoidal.Examples.Defs
public import Silmaril.Calculi.Forth.Typed.Examples.Effects

/-! # A stateful duplication primitive that can succeed, fault or go unanswered -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ToSSA.Effectful.Examples

open Effects Typed.Examples Isotope

variable {m : Type → Type} [Monad m]

abbrev Failure := Fault × Store Cell Nat

/-- An affirmative reply spends one credit. A refusal invokes the
existing primitive that clears the stack and increments the world. -/
def raw (gate : Nat → m Bool) : HandlerM m Cell Unit Nat := fun p st =>
  (fun go => if go then pureHandler machine p ⟨st.stack, st.world - 1⟩ else abort p st) <$> gate st.world

/-- The opcode sees just the cell being duplicated and the credit. -/
def metered (gate : Nat → m Bool) : Premonoidal.Concrete.Prefix spec (StateT Nat (ExceptT Failure m)) :=
  fun p e ok x w => ExceptT.mk ((fun go =>
    if go then .ok (Premonoidal.Examples.duplicate p e ok x, w - 1)
    else .error (.invalidOperand, ⟨[], w + 1⟩)) <$> gate w)

scoped instance (t : Kind) (a : Cell) : Decidable (spec.cell t a) := inferInstanceAs (Decidable (sort a = t))

/-- Compile the existing branch and two duplications. The supplied
monadic gate acts only when a duplication opcode requests a reply. -/
def compiled (gate : Nat → m Bool) (b : Bool) (w : Nat) : m (Except Failure (Value Cell × Nat)) :=
  let bad : StateT Nat (ExceptT Failure m) (Value Cell) := pure .unit
  let op := assignment machine.test (metered gate) bad
  ((execute bad op (compile twice) (encode (argument b))).run w).run

def credit : Nat → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

end Silmaril.Calculi.Forth.ToSSA.Effectful.Examples
