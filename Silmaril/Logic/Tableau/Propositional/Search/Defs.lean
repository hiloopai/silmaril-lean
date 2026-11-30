module

public import Silmaril.Logic.Tableau.Propositional.Defs

@[expose] public section

namespace Silmaril.Logic.Tableau.Propositional

open Silmaril.Logic.Institution.Examples.PL (Formula)

variable {P : Type}

/-- The sum of the syntax tree sizes of the pending formulas. -/
def Branch.pendingWeight (b : Branch P) : Nat :=
  (b.pending.map (fun f => count f.formula)).sum
where
  count : Formula P → Nat
    | .var _ | .bot => 1
    | .imp p q | .and p q | .or p q => count p + count q + 1

private theorem next_decreases (b : Branch P) :
    match b.next with
    | .one child => child.pendingWeight < b.pendingWeight
    | .two left right => left.pendingWeight < b.pendingWeight ∧ right.pendingWeight < b.pendingWeight
    | _ => True := by
  rcases b with ⟨_ | ⟨⟨f, sign⟩, rest⟩, literals⟩
  · trivial
  · cases f <;> cases sign <;> simp [Branch.next, Branch.pendingWeight, Branch.pendingWeight.count] <;> omega

/-- Search the finite propositional tableau, producing a certificate when every branch closes. -/
def Branch.findCertificate [DecidableEq P] (b : Branch P) : Option Certificate :=
  match _step : b.next with
  | .absurd => some .close
  | .atomic literals => if hasClash literals then some .close else none
  | .one child => (child.findCertificate).map .step
  | .two left right => do
    let l ← left.findCertificate
    let r ← right.findCertificate
    pure (.split l r)
termination_by b.pendingWeight
decreasing_by
  all_goals have hd := next_decreases b; rw [_step] at hd
  · exact hd
  · exact hd.1
  · exact hd.2

end Silmaril.Logic.Tableau.Propositional
