module

public import Silmaril.Logic.Consequence.Resolution.Defs
public import Silmaril.Logic.Consequence.Gentzen.Clausal.Dimacs.Defs

/-!
# Theory erasure of SMT assertions to DIMACS CNF

The assertion fragment is the one read by `Resolution.Holds`: `true`, `false`, `(not a)`,
`(or a…)` and `(and a…)` are connectives, and every other S-expression is an opaque theory atom.
A refutation in `Refutation.Unsat Holds` quantifies over every valuation `SE → Prop` of those
atoms, so it already ignores the meaning of the theory.

**Nodes.** `table Γ` lists the distinct connective and atom occurrences of the assertions,
in order of first occurrence, descending only through connectives. Identity is structural
equality of `SE` trees: two occurrences of the same atom tree are one node, and therefore one
DIMACS variable (`var Γ t = idxOf t + 1`). A connective node with the same tree is shared
as well.

**Clauses.** `definition t` is the Tseitin definition of a connective node over signed nodes;
atoms get no clauses. `clauses Γ` adds one unit clause per assertion. The DIMACS image
`cnf Γ` is the existing `Gentzen.Clausal.encode` along `var Γ`.

**Semantics.** A signed node is read by `Holds` itself, so any valuation `m` of the atoms
satisfies all definitions; when it satisfies the assertions it satisfies every clause.
`assignment Γ m` is the induced DIMACS assignment: the variable of node `t` is the truth of
`t` under `m`, in particular `m a` for an atom `a`. Unsatisfiability of the CNF therefore
refutes the assertions.

The converse is not claimed for theories: a satisfying assignment of `cnf Γ` gives values to
independent atoms and need not be realizable by any model of the erased theory.
-/

@[expose] public section

namespace Silmaril.Consequence.Resolution.Erasure

open Silmaril.Logic.Smt (SE)
open Silmaril.Logic.SAT (CNF Assignment)

/-- How `Holds` reads the head of a term. -/
inductive Shape where
  | top
  | bot
  | not (a : SE)
  | or (as : List SE)
  | and (as : List SE)
  | atom

/-- The head of a term, matching the cases of `Holds`. -/
def shape : SE → Shape
  | .atom s => if s = "true" then .top else if s = "false" then .bot else .atom
  | .list [] => .atom
  | .list (.list _ :: _) => .atom
  | .list (.atom h :: as) =>
    if h = "or" then .or as
    else if h = "and" then .and as
    else if h = "not" then (match as with | [a] => .not a | _ => .atom)
    else .atom

/-- The immediate connective arguments. -/
def Shape.children : Shape → List SE
  | .not a => [a]
  | .or as | .and as => as
  | _ => []

/-- A connective head with arguments `as`, as read by `shape`. -/
def connective (h : String) (as : List SE) : Bool :=
  h = "or" || h = "and" || (h = "not" && as.length == 1)

mutual

/-- The connective and atom nodes of a term, children first. -/
def nodes : SE → List SE
  | .atom s => [.atom s]
  | .list [] => [.list []]
  | .list (.list xs :: as) => [.list (.list xs :: as)]
  | .list (.atom h :: as) =>
    (if connective h as then nodesList as else []) ++ [.list (.atom h :: as)]

/-- The nodes of a list of terms. -/
def nodesList : List SE → List SE
  | [] => []
  | a :: as => nodes a ++ nodesList as

end

/-- The distinct nodes of the assertions, in order of first occurrence. -/
def table (Γ : List SE) : List SE := (Γ.flatMap nodes).eraseDups

/-- The DIMACS variable of a node: its one-based position in the table. -/
def var (Γ : List SE) (t : SE) : Nat := (table Γ).idxOf t + 1

/-- The theory atoms of the assertions, in order of first occurrence. -/
def atoms (Γ : List SE) : List SE :=
  (table Γ).filter fun t => match shape t with | .atom => true | _ => false

/-- The Tseitin definition of one node, over signed nodes. Atoms are unconstrained. -/
def definition (t : SE) : List (List (Signed SE)) :=
  match shape t with
  | .top => [[.pos t]]
  | .bot => [[.neg t]]
  | .not a => [[.neg t, .neg a], [.pos t, .pos a]]
  | .or as => (.neg t :: as.map .pos) :: as.map fun a => [.pos t, .neg a]
  | .and as => (.pos t :: as.map .neg) :: as.map fun a => [.neg t, .pos a]
  | .atom => []

/-- Every node definition, then one unit clause for each assertion. -/
def clauses (Γ : List SE) : List (List (Signed SE)) :=
  (table Γ).flatMap definition ++ Γ.map fun a => [.pos a]

/-- The emitted DIMACS CNF: the existing signed-clause encoding along `var Γ`. -/
def cnf (Γ : List SE) : CNF := Gentzen.Clausal.encode (var Γ) (clauses Γ)

/-- A signed node is read by `Holds` under the valuation of atoms. -/
def interpret (m : SE → Prop) (t : SE) : Prop := Holds m t

open Classical in
/-- The DIMACS assignment induced by a valuation of the atoms. Each variable of the table
receives the truth of its node, so repeated atoms receive one value. -/
noncomputable def assignment (Γ : List SE) (m : SE → Prop) : Assignment := fun n =>
  decide (∃ t ∈ table Γ, var Γ t = n ∧ Holds m t)

end Silmaril.Consequence.Resolution.Erasure
