module

public import Silmaril.Logic.ATP.Defs
public import Silmaril.Logic.Smt.Uflia.Thms

@[expose] public section

namespace Silmaril.Logic.Smt.Uflia.Convention

open Silmaril.Logic.Institution

variable {U : Type} {A : Signature U}

/-- A background over the existing QF-UFLIA models. Built-in equality and
arithmetic already have their fixed interpretations in these models. -/
noncomputable def presentation (A : Signature U) (background : Set (Formula A)) :
    Presentation (plain U).functor :=
  ⟨A, background⟩

/-- SMT assertions and theorem goals use the ATP convention in the QF-UFLIA room. -/
noncomputable abbrev Problem (A : Signature U) (background : Set (Formula A)) :=
  ATP.Problem (presentation A background)

/-- The built-in Boolean negation, at the same signature as the goal. -/
def neg (φ : Formula A) : Formula A := .app .not (fun _ => φ)

end Silmaril.Logic.Smt.Uflia.Convention
