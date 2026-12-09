module

import Silmaril.Logic.Smt.FiniteGuarded.Staged.Thms
meta import Silmaril.Logic.Smt.FiniteGuarded.Staged.Defs

namespace Silmaril.Logic.Smt.FiniteGuarded.Staged.Tests

private def Γ : List (String × Ty) := [("middle", .bool), ("width", .int)]
private def activity (enabled : Bool) (i : Fin 3) : Bool := if i = 1 then enabled else true
private def guards (i : Fin 3) : Term := if i = 1 then .var "middle" else .bool true
private def edges (a b : Fin 3) : Bool := decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2))
private def input : TermMatrix 3 := baseTerms guards fun a b => .bool (edges a b)
private def names : Names 3 := indexedNames "stage"
private def base (enabled : Bool) : Model := fun x => if x = "width" then .int 7 else .bool enabled
private def widthIsSeven : Term := eqTerm (.var "width") (.int 7)

-- Use the real SMT interpreter on every equation and output cell. In
-- particular disabling the middle blocks the only length-two path.
private def regression (enabled : Bool) : Bool := Id.run do
  let some block := warshall Γ input names | return false
  let ρ := base enabled
  let τ := block.extend ρ (guardedBase (activity enabled) edges)
  let evals := fun (m : Model) => block.asserts.all fun t => t.eval block.decls m == some (.bool true)
  let cell := names (3, 0, 2)
  let tampered : Model := fun x => if x = cell then .bool !enabled else τ x
  return block.decls.length == 38 && block.asserts.length == 36 &&
    block.decls.all (fun (x, ty) => (τ x).hasSort ty) && evals τ && !evals tampered &&
    (block.output 0 2).eval block.decls τ == some (.bool enabled) &&
    (block.output 0 0).eval block.decls τ == some (.bool false) &&
    (block.output 0 2).eval block.decls τ == (warshallTerms input 0 2).eval Γ ρ &&
    widthIsSeven.eval block.decls τ == some (.bool true) && τ "middle" == ρ "middle"

#guard regression true && regression false

#guard (warshall ((names (0, 0, 0), .int) :: Γ) input names).isNone
#guard (warshall Γ input (fun _ => "repeated")).isNone
#guard (warshall (("middle", .int) :: Γ) input names).isNone

end Silmaril.Logic.Smt.FiniteGuarded.Staged.Tests
