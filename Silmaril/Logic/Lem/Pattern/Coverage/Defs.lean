module

public import Silmaril.Logic.Lem.Pattern.Defs

/-! # A finite sufficient test for coverage of a pattern matrix -/

@[expose] public section

namespace Silmaril.Logic.Lem.Pattern

open Core

/-- Specialize every row at the same bit. This preserves correlations between columns. -/
def Cube.restrict (key : Path) (v : Bool) (c : Cube) : Option Cube :=
  if (key, !v) ∈ c then none else some (c.filter fun t => t.1 != key)

/-- Split on an outstanding test. An empty row wins on every remaining assignment. -/
def Cube.covers : Nat → List Cube → Bool
  | 0, cs => cs.any List.isEmpty
  | fuel + 1, cs =>
    if cs.any List.isEmpty then true else
    match cs with
    | ((key, _) :: _) :: _ =>
      covers fuel (cs.filterMap (Cube.restrict key false)) &&
      covers fuel (cs.filterMap (Cube.restrict key true))
    | _ => false

variable [TypeModel] [Observations] {F : Fragment} {M : Model F}
  {n : Nat} {l : Locals n} {a r : Ty n}

/-- An unsupported refutable decomposition contributes no row. -/
def Pat.cube : {a : Ty n} → Pat M a → Option Cube
  | _, .wild | _, .bind _ => some []
  | _, .both p q => do return (← p.cube) ++ (← q.cube)
  | _, .via v p =>
    match v.route? with
    | none => if (Pat.via v p).irrefutable then some [] else none
    | some route => do return route.guard ++ Cube.under route.path (← p.cube)

def covered (cs : List (Clause M l a r)) : Bool :=
  let rows := cs.filterMap fun c => c.pat.cube
  hasCatchAll cs || Cube.covers rows.flatten.length rows

end Silmaril.Logic.Lem.Pattern
