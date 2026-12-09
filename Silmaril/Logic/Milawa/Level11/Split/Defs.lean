module

public import Silmaril.Logic.Milawa.Level11.Checked.Defs

/-! The typed SPLIT-FIRST and SPLIT-ALL guards and backward proof partitions. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Split

open Level1 (Appeal)

structure Options where
  lift : Bool
  liftLimit : Nat
  splitLimit : Nat

structure FirstExtras where
  options : Options
  length : Nat

structure AllExtras where
  options : Options
  lengths : List Nat

/-- The two components of the source `clause.split` result. Both are
computed before tactic validation. -/
structure Result where
  progress : Bool
  goals : Goals

/-- The clause-splitting construction supplied by the lower-level port. -/
abbrev Construction := Options → Clause → Result

/-- The source combines cleaning, splitting and lifting progress. The
length shortcuts in `clause.split` follow from these list comparisons. -/
def progress (options : Options) (original lifted : Clause) (raw cleaned : Goals) : Bool :=
  (raw != cleaned) || (raw != [lifted.reverse]) || (options.lift && lifted != original.reverse)

def firstSourceOk (split : Construction) (extras : FirstExtras) (old current : Goals) : Bool :=
  match old with
  | [] => false
  | clause :: tail =>
    let result := split extras.options clause
    result.progress && extras.length == result.goals.length && current == result.goals ++ tail

def splitList (split : Construction) (options : Options) (old : Goals) : List Result :=
  old.map (split options)

def allSourceOk (split : Construction) (extras : AllExtras) (old current : Goals) : Bool :=
  let results := splitList split extras.options old
  let groups := results.map Result.goals
  results.any Result.progress && extras.lengths == groups.map List.length && current == groups.flatten

def FirstSourceGuard (split : Construction) (extras : FirstExtras) (old current : Goals) : Prop :=
  ∃ clause tail, old = clause :: tail ∧
    let result := split extras.options clause
    result.progress = true ∧ extras.length = result.goals.length ∧
      current.take extras.length = result.goals ∧ current.drop extras.length = tail

def AllSourceGuard (split : Construction) (extras : AllExtras) (old current : Goals) : Prop :=
  let results := splitList split extras.options old
  let groups := results.map Result.goals
  (∃ result ∈ results, result.progress = true) ∧
    extras.lengths = groups.map List.length ∧ current = groups.flatten

/-- The source partition takes an ordered prefix for each length, including zero. -/
def partition {α : Type} : List Nat → List α → List (List α)
  | [], _ => []
  | count :: counts, xs => xs.take count :: partition counts (xs.drop count)

/-- An executable clause builder specialised to a context and split options. -/
abbrev Builder := Clause → List Appeal → Option Appeal

def BuilderComplete (split : Construction) (ctx : Context) (options : Options)
    (build : Builder) : Prop :=
  ∀ clause, goalsOk ctx [clause] = true →
    ∀ children : GoalVector ctx (split options clause).goals,
    ∃ (claim : Formula) (parent : CheckedAppeal ctx claim),
      clauseFormula clause = some claim ∧ build clause children.proofs = some parent.appeal

def compileFirst (split : Construction) (ctx : Context) (extras : FirstExtras) (build : Builder)
    (old current : Goals) : BackwardStep ctx old current := fun children => do
  if !firstSourceOk split extras old current then none else
    match old with
    | [] => none
    | clause :: _ => do
      let parent ← build clause (children.proofs.take extras.length)
      GoalVector.check ctx old (parent :: children.proofs.drop extras.length)

def compileAll (split : Construction) (ctx : Context) (extras : AllExtras) (build : Builder)
    (old current : Goals) : BackwardStep ctx old current := fun children => do
  if !allSourceOk split extras old current then none else
    let groups := partition extras.lengths children.proofs
    let parents ← (old.zip groups).mapM (fun (clause, proofs) => build clause proofs)
    GoalVector.check ctx old parents

end Silmaril.Milawa.Level11.Split
