module

public import Silmaril.Logic.Milawa.Level11.Split.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.Split

public section

namespace Silmaril.Milawa.Level11.Split

open Level1 (Appeal)

theorem first_iff (split : Construction) (extras : FirstExtras) (old current : Goals) :
    firstSourceOk split extras old current = true ↔ FirstSourceGuard split extras old current :=
  Proofs.first_iff split extras old current

theorem all_iff (split : Construction) (extras : AllExtras) (old current : Goals) :
    allSourceOk split extras old current = true ↔ AllSourceGuard split extras old current :=
  Proofs.all_iff split extras old current

theorem partition_flatten {α : Type} (groups : List (List α)) :
    partition (groups.map List.length) groups.flatten = groups :=
  Proofs.partition_flatten groups

/-- A checked vector for the flattened goals supplies the source partition's
sum-of-lengths guard. -/
theorem partition_length_guard {ctx : Context} (groups : List Goals)
    (v : GoalVector ctx groups.flatten) : (groups.map List.length).sum = v.proofs.length :=
  Proofs.partition_length_guard groups v

/-- The partition of a checked flattened vector preserves every goal formula
and every appeal in order, including empty rows. -/
theorem partition_matches {ctx : Context} (groups : List Goals)
    (v : GoalVector ctx groups.flatten) :
    let parts := partition (groups.map List.length) v.proofs
    groups.mapM goalFormulas = some (parts.map (List.map Appeal.claim)) ∧
      parts.flatten = v.proofs :=
  Proofs.partition_matches groups v

/-- Rebuild the first old clause and retain the original child appeals after
the split prefix, in order and without modifying the appeals. -/
theorem first_complete {split : Construction} {ctx : Context} {extras : FirstExtras}
    {build : Builder} {old current : Goals}
    (ready : BuilderComplete split ctx extras.options build)
    (oldOk : goalsOk ctx old = true)
    (source : firstSourceOk split extras old current = true)
    (children : GoalVector ctx current) :
    ∃ prior, compileFirst split ctx extras build old current children = some prior ∧
      ∃ clause tail parent, old = clause :: tail ∧
        build clause (children.proofs.take extras.length) = some parent ∧
        prior.proofs = parent :: children.proofs.drop extras.length :=
  Proofs.first_complete ready oldOk source children

/-- Each old clause is rebuilt from its own ordered partition of the current
vector. Empty partitions have their own old clause and builder call. -/
theorem all_complete {split : Construction} {ctx : Context} {extras : AllExtras}
    {build : Builder} {old current : Goals}
    (ready : BuilderComplete split ctx extras.options build)
    (oldOk : goalsOk ctx old = true)
    (source : allSourceOk split extras old current = true)
    (children : GoalVector ctx current) :
    ∃ prior, compileAll split ctx extras build old current children = some prior ∧
      ((old.zip (partition extras.lengths children.proofs)).mapM
        fun (clause, proofs) => build clause proofs) = some prior.proofs :=
  Proofs.all_complete ready oldOk source children

end Silmaril.Milawa.Level11.Split
