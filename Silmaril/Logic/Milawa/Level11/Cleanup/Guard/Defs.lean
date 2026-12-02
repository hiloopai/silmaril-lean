module

public import Silmaril.Logic.Milawa.Level11.Cleanup.Normalize

@[expose] public section

namespace Silmaril.Milawa.Level11

def simpleNegativeGuts : Term → Option Term
  | .call "NOT" (.cons arg .nil) => some arg
  | _ => none

def obvious : Term → Bool
  | .quote value => value != .nil
  | .call "NOT" (.cons (.quote (.symbol "NIL")) .nil) => true
  | _ => false

def absurdLiteral (term : Term) : Bool :=
  match simpleNegativeGuts term with
  | some (.quote value) => value != .nil
  | some _ => false
  | none => term == .quote .nil

def complement (term : Term) : Term :=
  (simpleNegativeGuts term).getD (unary "NOT" term)

def hasComplement : Clause → Bool
  | [] => false
  | term :: tail => tail.contains (complement term) || hasComplement tail

def deduplicate : Clause → Clause
  | [] => []
  | head :: tail => if tail.contains head then deduplicate tail else head :: deduplicate tail

def removeSupersets (done : Goals) : Goals → Goals
  | [] => done.reverse
  | clause :: tail =>
      if (tail.any fun other => other.all clause.contains) ||
          (done.any fun other => other.all clause.contains) then
        removeSupersets done tail
      else
        removeSupersets (clause :: done) tail

/-- The clause cleanup result. Failure denotes an empty clause after absurd terms
are removed. The empty goal vector is a successful result when all goals close. -/
def cleanupGoals (goals : Goals) : Option Goals := do
  let normalized := goals.map (List.map (normalizeNots false))
  let remaining := normalized.filter (fun clause => !(clause.any obvious || hasComplement clause))
  let stripped := remaining.map (List.filter (fun term => !absurdLiteral term))
  if stripped.any List.isEmpty then none
  else some (removeSupersets [] (stripped.map deduplicate))

def cleanupSourceOk (old new : Goals) : Bool :=
  new != old && cleanupGoals old == some new

def CleanupCover (old new : Goals) : Prop :=
  ∀ raw ∈ old, let normalized := raw.map (normalizeNots false)
    normalized.any obvious = false → hasComplement normalized = false →
    ∃ small ∈ new, small ⊆ normalized

end Silmaril.Milawa.Level11
