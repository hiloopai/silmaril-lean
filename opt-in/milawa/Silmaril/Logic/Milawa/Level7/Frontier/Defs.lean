module

public import Silmaril.Logic.Milawa.Level6.Native.Defs

public section

namespace Silmaril.Milawa.Level7.Frontier

open Level4 (applyTerm nilTerm notTerm negativeGuts)
open Level6.Native (factorTerm splitFrontier termWeight unlimitedFrontier)
open Level5.ClauseUpdate (disjoin literal)

mutual
  private def simple : Term → Bool
    | .call "IF" (.cons _ (.cons _ (.cons _ .nil))) => false
    | .call _ args | .lambdaApp _ _ args => simpleArgs args
    | _ => true

  private def simpleArgs : Arguments → Bool
    | .nil => true
    | .cons head rest => simple head && simpleArgs rest
end

private def lifted : Term → Bool
  | .call "IF" (.cons a (.cons b (.cons c .nil))) => lifted a && lifted b && lifted c
  | .call _ args | .lambdaApp _ _ args => simpleArgs args
  | _ => true

mutual
  private def tests (term : Term) (rest : List Term) : List Term :=
    match term with
    | .call "IF" (args@(.cons a (.cons b (.cons c .nil)))) =>
      if simple a then a :: tests b (tests c rest) else testsArgs args rest
    | .call _ args | .lambdaApp _ _ args => testsArgs args rest
    | _ => rest

  private def testsArgs (args : Arguments) (rest : List Term) : List Term :=
    match args with
    | .nil => rest
    | .cons head tail => tests head (testsArgs tail rest)
end

private def cases (term : Term) (assignment : List (Term × Bool)) : List Term → Term
  | [] => factorTerm assignment term
  | test :: rest =>
    let yes := cases term ((test, true) :: assignment) rest
    let no := cases term ((test, false) :: assignment) rest
    if yes == no then yes else applyTerm "IF" [test, yes, no]

private def liftArguments (term : Term) (args : Arguments) (limit : Nat) : Term × Nat :=
  if simpleArgs args then (term, limit)
  else
    let chosen := (tests term []).take limit
    (cases term [] chosen, limit - chosen.length)

private def liftPass (term : Term) (limit : Nat) : Term × Nat :=
  match term with
  | .call "IF" (.cons a (.cons b (.cons c .nil))) =>
    let (a', left) := liftPass a limit
    let (b', middle) := liftPass b left
    let (c', right) := liftPass c middle
    (applyTerm "IF" [a', b', c'], right)
  | .call _ args | .lambdaApp _ _ args => liftArguments term args limit
  | _ => (term, limit)

private def boundedLift (fuel limit : Nat) (term : Term) : Option Term := do
  if limit == 0 || lifted term then return term
  let fuel + 1 := fuel | none
  let (next, remaining) := liftPass term limit
  if remaining < limit then boundedLift fuel remaining next else none
termination_by fuel

private def normalize : Nat → Term → Option Term
  | 0, _ => none
  | fuel + 1, term =>
    match negativeGuts term with
    | none => some term
    | some inner =>
      match negativeGuts inner with
      | none => some (notTerm inner)
      | some gut => normalize fuel gut

private def complement : Term → Term
  | .call "NOT" (.cons gut .nil) => gut
  | term => notTerm term

private def complementary : List Term → Bool
  | [] => false
  | head :: rest => rest.contains (complement head) || complementary rest

private def obvious (term : Term) : Bool :=
  match negativeGuts term, term with
  | some gut, _ => gut == nilTerm
  | none, .quote value => value != .nil
  | _, _ => false

private def absurd (term : Term) : Bool :=
  match negativeGuts term with
  | some (.quote value) => value != .nil
  | _ => term == nilTerm

private def dropRepeats : List Term → List Term
  | [] => []
  | head :: rest => if rest.contains head then dropRepeats rest else head :: dropRepeats rest

private def removeSupersets (done : List (List Term)) : List (List Term) → List (List Term)
  | [] => done.reverse
  | candidate :: remaining =>
    let covered := fun other : List Term => other.length ≤ candidate.length && other.all candidate.contains
    if remaining.any covered || done.any covered then removeSupersets done remaining
    else removeSupersets (candidate :: done) remaining

private def clean (clauses : List (List Term)) : Option (List (List Term)) := do
  let cleaned ← clauses.foldlM (init := []) fun acc clause => do
    let normalized ← clause.reverse.mapM (fun term => normalize (termWeight term + 1) term)
    if normalized.any obvious || complementary normalized then return acc
    return (normalized.reverse.filter (fun term => !absurd term)) :: acc
  if cleaned.any List.isEmpty then return clauses
  return removeSupersets [] (cleaned.reverse.map dropRepeats)

/-- Ordered source residuals in the no-lift and small positive lift-limit
arms. A zero limit with lift enabled requests unbounded lifting and is
outside this slice. Every original nonzero lift limit is at most ten. -/
def residuals (lift : Bool) (liftLimit splitLimit : Nat) (clause : List Term) :
    Option (List Formula) := do
  let liftedClause ← if lift then do
    if liftLimit == 0 || liftLimit > 10 then none else
      clause.reverse.mapM (boundedLift liftLimit liftLimit)
    else some clause
  let frontier ← if splitLimit == 0 then unlimitedFrontier liftedClause
    else splitFrontier liftedClause splitLimit
  (← clean frontier).mapM (fun residual => disjoin (residual.map literal))

end Silmaril.Milawa.Level7.Frontier
