module

/-! # Sort constraints over parameters

A small, elaborator-independent typing abstraction: `n` parameters each take one
sort from a finite list `all`, subject to constraints that fix one parameter's
sort or equate two parameters' sorts.

* The reference is enumeration: `admissible all n cs` lists every assignment in
  `assignments all n` (there are `all.length ^ n`) that satisfies every constraint.
* `solve all n cs` decides the same question by domain narrowing, in time
  polynomial in `n`, `all.length` and `cs.length`. Its answer is checked against
  the constraints before it is returned.

`Thms.lean` proves `solve` sound and complete against `admissible`. Free
parameters receive the first sort in `all`. See `docs/projects/logic/tla-elaborator.md`.
-/

public section

namespace Silmaril.Logic.Temporal.TLA.SortConstraints

/-- A constraint on parameters, named by their position. -/
inductive Constraint (α : Type) where
  /-- Parameter `index` has sort `sort`. -/
  | fixed (index : Nat) (sort : α)
  /-- Parameters `left` and `right` have the same sort. -/
  | same (left right : Nat)
  deriving DecidableEq, Repr

variable {α : Type} [DecidableEq α]

/-- An assignment satisfies a constraint. Positions outside the assignment
satisfy nothing. -/
@[expose] def Constraint.Holds (assignment : List α) : Constraint α → Prop
  | .fixed i sort => assignment[i]? = some sort
  | .same i j => assignment[i]?.isSome ∧ assignment[i]? = assignment[j]?

instance (assignment : List α) (c : Constraint α) : Decidable (c.Holds assignment) :=
  match c with
  | .fixed .. => inferInstanceAs (Decidable (_ = _))
  | .same .. => inferInstanceAs (Decidable (_ ∧ _))

/-- Every assignment of sorts from `all` to `n` parameters. For `n + 1`, each
assignment of the last `n` parameters is extended by every sort, in `all` order. -/
@[expose] def assignments (all : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => (assignments all n).flatMap fun rest => all.map (· :: rest)

/-- The reference: the enumerated assignments that satisfy every constraint. -/
@[expose] def admissible (all : List α) (n : Nat) (cs : List (Constraint α)) : List (List α) :=
  (assignments all n).filter fun assignment => decide (∀ c ∈ cs, c.Holds assignment)

/-- Domains: the sorts still possible for each parameter. -/
abbrev Domains (α : Type) := List (List α)

/-- Whether constraint `c` still allows parameter `i` to have sort `x`, given
the current domains. -/
@[expose] def Constraint.allows (domains : Domains α) (i : Nat) (x : α) : Constraint α → Bool
  | .fixed k sort => k != i || decide (x = sort)
  | .same k l =>
    (k != i || decide (x ∈ domains.getD l [])) && (l != i || decide (x ∈ domains.getD k []))

/-- One simultaneous narrowing round: keep the sorts every constraint allows. -/
@[expose] def refine (cs : List (Constraint α)) (domains : Domains α) : Domains α :=
  domains.mapIdx fun i d => d.filter fun x => cs.all (·.allows domains i x)

/-- Narrow until a round changes nothing, for at most `fuel` rounds. -/
@[expose] def narrow (cs : List (Constraint α)) : Nat → Domains α → Domains α
  | 0, domains => domains
  | fuel + 1, domains =>
    let next := refine cs domains
    if next = domains then domains else narrow cs fuel next

/-- Total number of sorts left in all domains. Each changing round removes one. -/
@[expose] def size (domains : Domains α) : Nat := (domains.map List.length).sum

/-- For each domain, the first sort of `all` in it; `none` if some domain is empty. -/
@[expose] def pick (all : List α) : Domains α → Option (List α)
  | [] => some []
  | d :: rest => do
    let x ← all.find? (· ∈ d)
    let xs ← pick all rest
    return x :: xs

/-- A satisfying assignment of sorts from `all` to `n` parameters, or `none` when
none exists. The narrowed domains propose one, and it is checked before it is returned. -/
@[expose] def solve (all : List α) (n : Nat) (cs : List (Constraint α)) : Option (List α) := do
  let assignment ← pick all (narrow cs (n * all.length + 1) (List.replicate n all))
  if ∀ c ∈ cs, c.Holds assignment then some assignment else none

end Silmaril.Logic.Temporal.TLA.SortConstraints
