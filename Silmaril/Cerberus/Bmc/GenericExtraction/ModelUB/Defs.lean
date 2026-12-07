module

public import Silmaril.Cerberus.Bmc.GenericExtraction.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GenericExtraction.ModelUB

open Cat ConcreteRC11 Preexec PreexecCat

/-- Ground readouts of `getGuard` and the named CAT `race` relation from one
pre-block model. A bit means the successful no-completion read returned `L_TRUE`.
This does not represent a failed evaluation (`Model.eval = None`). -/
structure Readout (n : Nat) where
  guardTrue : Fin n → Bool
  raceTrue : Matrix n

variable {σ : Type}

/-- The pinned extractor first filters rows by guard and display, selects true
`race` pairs, then removes all initial endpoints. The intersection of the two
row masks can equivalently be taken before selecting the pairs. -/
def edges (p : Preexecution σ) (c : Candidate (ids p).length) (display : Bool)
    (s : Readout (ids p).length) : Edges :=
  let visible := fun a => (c.event a).form.showInReport display && ((c.event a).thread != .initial)
  let rows := (vertices (ids p).length).filter fun a => s.guardTrue a && visible a
  projectEdges p (rows.flatMap fun a => (rows.filter (s.raceTrue a)).map fun b => (a, b))

/-- The readouts must match the concrete candidate before display filtering.
This premise does not certify the upstream model, its assertions, or the blocker. -/
structure Agrees {n : Nat} (s : Readout n) (η : Env n) : Prop where
  guard : s.guardTrue = η.active
  race : s.raceTrue = RC11.matrix η "race"

/-- Only a consistent extracted execution exposes a UB report. -/
def ubView : Except Error Outcome → Option (List (String × Edges) × Bool)
  | .ok (.execution e) => some (e.ub, e.raceFree)
  | _ => none

end Silmaril.Cerberus.Bmc.GenericExtraction.ModelUB
