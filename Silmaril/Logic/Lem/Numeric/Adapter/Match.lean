module

public import Silmaril.Logic.Lem.Numeric.Solver.Thms
public import Silmaril.Logic.Lem.Numeric.Source.Check

/-! # Selecting numeric and ordinary arguments from observed types -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Core (NumExpr)
open Elaboration (Check reject)

variable {m n l k : Nat}

abbrev Observations (m l n k : Nat) := List (Ty m l × Ty n k)

/-- Align observed argument types and an optional result with a curried scheme.
An unapplied result can itself be a function. -/
def observe (a : Ty m l) (ex : Source.Expected (Ty n k)) : Observations m l n k :=
  go a ex.args
where
  go : Ty m l → List (Option (Ty n k)) → Observations m l n k
    | t, [] => ex.result.toList.map (t, ·)
    | .arr x y, v :: vs => v.toList.map (x, ·) ++ go y vs
    | _, _ => []

structure Slots (m l n k : Nat) where
  types : List (Fin m × Ty n k) := []
  sizes : Solver.Equations l k := []

def Slots.append (a b : Slots m l n k) : Slots m l n k :=
  ⟨a.types ++ b.types, a.sizes ++ b.sizes⟩

/-- Collect proposals through identical nominal heads. Recheck the entire
observed types after solving, including repeated ordinary parameters. -/
def collect : Ty m l → Ty n k → Slots m l n k
  | .param i, a => { types := [(i, a)] }
  | .list t, .list a => collect t a
  | .arr t u, .arr a b | .prod t u, .prod a b => (collect t a).append (collect u b)
  | .named c xs ts, .named d ys us =>
    if h : c = d then
      let sizes := List.ofFn fun i => (xs i, ys (h ▸ i))
      let args := List.ofFn fun i => collect (ts i) (us (h ▸ i))
      args.foldl Slots.append { sizes }
    else {}
  | _, _ => {}
termination_by structural a _ => a

/-- Keep observations in spine order, including every repeated slot. -/
def collectAll (obs : Observations m l n k) : Slots m l n k :=
  obs.foldl (fun acc e => acc.append (collect e.1 e.2)) {}

namespace Candidate

abbrev PartialSizes (l k : Nat) := Fin l → Option (NumExpr k)

def known (σ : PartialSizes l k) : NumExpr l → Option (NumExpr k)
  | .var i => σ i
  | .lit c => some (.lit c)
  | .add a b => NumExpr.add <$> known σ a <*> known σ b
  | .mul a b => NumExpr.mul <$> known σ a <*> known σ b

/-- Isolate a missing summand or divide by a known, positive factor
under the caller's ranges. The selector still checks the original
observations and all callee constraints. -/
def isolate (σ : PartialSizes l k) (i : Fin l) (lhs : NumExpr l)
    (rhs : NumExpr k) (cs : List (Constraint k) := []) : Option (NumExpr k) :=
  match lhs with
  | .add a b =>
    let diff := fun t => (known σ t).bind fun x => Solver.width? cs x rhs
    (diff a).bind (fun y => isolate σ i b y cs) <|>
    (diff b).bind (fun y => isolate σ i a y cs) <|> Solver.pivot? i (lhs, rhs)
  | .mul a b =>
    let divide := fun t => (known σ t).bind fun x => Solver.factor? cs x rhs
    (divide a).bind (fun y => isolate σ i b y cs) <|>
    (divide b).bind (fun y => isolate σ i a y cs) <|> Solver.pivot? i (lhs, rhs)
  | _ => Solver.pivot? i (lhs, rhs)

def fromRanges (σ : PartialSizes l k) (i : Fin l) (c : Constraint l)
    (cs : List (Constraint k) := []) : Option (NumExpr k) :=
  match c with
  | .eq a b => (known σ b).bind (isolate σ i a · cs) <|> (known σ a).bind (isolate σ i b · cs)
  | .le .. => none

/-- Propagate independent pivots through declared equations. Inequalities
never choose an otherwise undetermined parameter. -/
def propagate (rs : List (Constraint l)) (es : Solver.Equations l k)
    (fuel : Nat) (σ : PartialSizes l k) (cs : List (Constraint k) := []) : Option (Fin l → NumExpr k) :=
  match fuel with
  | 0 => none
  | fuel+1 =>
    let next := _root_.Vector.ofFn fun i => σ i <|> es.findSome? (fun e => isolate σ i e.1 e.2 cs)
      <|> rs.findSome? (fromRanges σ i · cs)
    if h : ∀ i : Fin l, (next[i.val]).isSome then some fun i => (next[i.val]).get (h i)
    else propagate rs es fuel (fun i => next[i.val]) cs

/-- A single observation such as `a + 2*b = y + x + y` need
not determine two arbitrary natural numbers. In an open caller it can
distinguish two renamed variables. Only propose a permutation when
every variable has a distinct nonzero signature on the unit inputs.
The selector checks the original polynomials and ranges afterwards. -/
def rename? (es : Solver.Equations l k) : Option (Fin l → NumExpr k) := do
  guard (l == k)
  let probe := fun {n : Nat} (i : Fin n) (p : NumExpr n) =>
    p.eval (fun j => if i == j then 1 else 0) - p.eval (fun _ => 0)
  let caller := (List.finRange k).map fun j => (j, es.map fun e => probe j e.2)
  let image := _root_.Vector.ofFn fun i : Fin l => Id.run do
    let coeffs := es.map fun e => probe i e.1
    unless coeffs.any (· != 0) do return none
    let [(j, _)] := caller.filter (fun p => p.2 == coeffs) | return none
    return some j
  guard image.toList.Nodup
  if h : ∀ i : Fin l, (image[i.val]).isSome then return fun i => .var ((image[i.val]).get (h i))
  else none

end Candidate

/-- Look for an inhabitant without enumerating a size interval. Propagate
simple lower bounds and definitions, then check *all* original constraints. -/
def propose (ν : Assignment k) (c : Constraint k) : Assignment k :=
  let set := fun i a j => if j = i then a else ν j
  match c with
  | .eq (.var i) a | .eq a (.var i) => set i (a.eval ν)
  | .le a (.var i) => set i (max (ν i) (a.eval ν))
  | _ => ν

def witness? (cs : List (Constraint k)) : Option {ν // Satisfies cs ν} :=
  go (k+1) (fun _ => 0) <|> do
    let σ ← Candidate.propagate (k := 0) cs [] k (fun _ => none)
    let ν := fun i => (σ i).eval Fin.elim0
    if ok : Satisfies cs ν then some ⟨ν, ok⟩ else none
where
  go : Nat → Assignment k → Option {ν // Satisfies cs ν}
    | 0, _ => none
    | fuel+1, ν =>
      if h : Satisfies cs ν then some ⟨ν, h⟩
      else
        let vals := _root_.Vector.ofFn (cs.foldl propose ν)
        go fuel (fun i => vals[i.val])

/-- An instance certificate refers to the callee and actual types independently
of slot collection or solver success. -/
structure Match (s : Scheme m l) (cs : List (Constraint k)) (obs : Observations m l n k) where
  types : Fin m → Ty n k
  sizes : Fin l → NumExpr k
  admitted : ∀ ν, Satisfies cs ν → Satisfies s.ranges (fun i => (sizes i).eval ν)
  agrees : ∀ ν, Satisfies cs ν → ∀ e ∈ obs,
    (e.1.erase (fun i => (sizes i).eval ν)).subst (fun i => (types i).erase ν) = e.2.erase ν

/-- Check all observations and callee ranges for a proposed size substitution. -/
def checkMatch (s : Scheme m l) (cs : List (Constraint k)) (obs : Observations m l n k)
    (candidates : Slots m l n k) (σ : Fin l → NumExpr k) (sp : Surface.Span) : Check (Match s cs obs) := do
  let τ ← Elaboration.gather fun i =>
    match candidates.types.lookup i with
    | some a => .ok a
    | none => reject sp "undetermined type argument of numeric instance"
  if admitted : (s.subst σ).ranges.all (Solver.proves cs) then
    if agrees : obs.all (fun e => Solver.compatible cs (e.1.subst τ σ) e.2) then
      return ⟨τ, σ, Solver.instance_sound s σ admitted, by
        intro ν ok e mem
        rw [← Ty.erase_subst]
        exact Solver.compatible_sound (List.all_eq_true.mp agrees e mem) ν ok⟩
    else reject sp "inconsistent nominal or type arguments"
  else reject sp "unproved numeric instance constraints"

def select (s : Scheme m l) (cs : List (Constraint k)) (obs : Observations m l n k)
    (sp : Surface.Span) : Check (Match s cs obs) := do
  let candidates := collectAll obs
  let some σ := Solver.solve? cs candidates.sizes <|>
      Candidate.propagate s.ranges candidates.sizes l (fun _ => none) cs <|> Candidate.rename? candidates.sizes
    | reject sp "undetermined or inconsistent numeric instance"
  checkMatch s cs obs candidates σ sp

end Silmaril.Logic.Lem.Numeric.Adapter
