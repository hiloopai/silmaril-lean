module

public import Silmaril.SSA.SameBaseConsequence.Enumeration

/-!
# Freezing an argument across a loop back edge

Use the unmodified `SameBaseConsequence.Orbit.signature`. The sole
premise is one equation in a one-variable context.
-/

@[expose] public section

namespace Silmaril.SSA.FiniteConsequence.Freeze

open _root_.SSA Silmaril.SSA.CalculusInstitution Silmaril.SSA.SameBaseConsequence.Orbit

abbrev Argument := Tm signature .pure [state] state

def current : Argument := .var .z

def initial : Argument := Tm.pop (S := signature) Op.start .unit

def successor : Argument := Tm.pop (S := signature) Op.next current

def call (x : Argument) : Tm signature .imp [state] reply := .eop () x.up

/-- Equality of computations, including their effects, for every x. -/
def invariant : Sentence (direct .imp) signature :=
  Equation.native ⟨([state], reply), call successor, call current⟩

/-- The tag alone controls the loop. A right reply advances the local
state by one pure step. Its payload does not replace the state. -/
def branch : Tm signature .pure [reply, state] reply :=
  .case (.var .z) (.inl (.var .z))
    (.inr (Tm.pop (S := signature) Op.next (.var (.s (.s .z)))))

def body (x : Argument) : Tm signature .imp [state] reply := .let_ (call x) branch.up

def program (x : Argument) : Tm signature .imp [] .unit := .iter (numeral 0).up (body x)

/-- Replace just the argument. Both programs make the call on every
iteration, test its tag and update their state on continuation. -/
def rewrite : Sentence (direct .imp) signature :=
  Equation.native ⟨([], .unit), program current, program initial⟩

end Silmaril.SSA.FiniteConsequence.Freeze
