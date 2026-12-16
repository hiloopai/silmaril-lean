module

public import Silmaril.SSA.CalculusInstitution.KleisliImageSatisfaction
public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/-!
# A loop equation in Neel Krishnaswami's λ_iter

This example and the consequence comparison are new. For the syntax,
iteration laws and relational semantics see `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.SSA.SameBaseConsequence.Orbit

open _root_.SSA Silmaril.SSA.CalculusInstitution

/-- The two pure instructions name an initial state and a transition. -/
inductive Op where
  | start
  | next

/-- One freely interpreted sort, two pure instructions and one effectful
step. The left summand means exit. -/
abbrev signature : Sig where
  Base := Unit
  POp := Op
  EOp := Unit
  psrc
    | .start => .unit
    | .next => .base ()
  ptrg _ := .base ()
  esrc _ := .base ()
  etrg _ := .sum .unit (.base ())

abbrev state : signature.Ty := .base ()
abbrev reply : signature.Ty := .sum .unit state

/-- There is no built-in natural number type. These are closed terms. -/
def numeral : ℕ → Tm signature .pure [] state
  | 0 => Tm.pop (S := signature) Op.start .unit
  | n + 1 => Tm.pop (S := signature) Op.next (numeral n)

def step : Tm signature .imp [state] reply := .eop () (.var .z)

def advance : Tm signature .pure [state] reply := .inr (Tm.pop (S := signature) Op.next (.var .z))

/-- The step agrees with a pure continue at the nth named state. -/
def test (n : ℕ) : Sentence (direct .imp) signature :=
  Equation.native ⟨([], reply), .let_ (numeral n).up step, .let_ (numeral n).up advance.up⟩

def premises : Set (Sentence (direct .imp) signature) := Set.range test

/-- The two closed loops have the same computation of unit type. -/
def conclusion : Sentence (direct .imp) signature :=
  Equation.native ⟨([], .unit), .iter (numeral 0).up step, .iter (numeral 0).up advance.up⟩

end Silmaril.SSA.SameBaseConsequence.Orbit
