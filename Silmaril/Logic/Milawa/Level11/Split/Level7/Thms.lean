module

public import Batteries.Data.List.Basic
public import Silmaril.Logic.Milawa.Level11.Split.Level7.Defs
public import Silmaril.Logic.Milawa.Level11.Split.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.SplitLevel7

public section

namespace Silmaril.Milawa.Level11.Split.Level7Adapter

theorem goals_eq (options : Options) (clause : Clause) :
    (construction options clause).goals =
      ClauseRules.Level7.residuals (lowerExtras options clause) := rfl

theorem sourceFacts_of_level6 {ctx : Context} (ready : Level6.SourceContext ctx) :
    SourceFacts ctx :=
  Proofs.sourceFacts_of_level6 ready

theorem first_ok_iff (extras : FirstExtras) (old current : Goals) :
    firstOk extras old current = true ↔ FirstSourceGuard construction extras old current :=
  first_iff construction extras old current

theorem all_ok_iff (extras : AllExtras) (old current : Goals) :
    allOk extras old current = true ↔ AllSourceGuard construction extras old current :=
  all_iff construction extras old current

/-- Recover the first old clause from the exact prefix and retain the original
tail appeals in order. -/
theorem first_witness {ctx : Context} {extras : FirstExtras} {old current : Goals}
    (ready : Level6.SourceContext ctx) (oldOk : goalsOk ctx old = true)
    (accepted : firstOk extras old current = true) (children : GoalVector ctx current) :
    ∃ prior : GoalVector ctx old, ∃ clause tail parent, old = clause :: tail ∧
      RowWitness ctx extras.options clause (children.proofs.take extras.length) parent ∧
      prior.proofs = parent :: children.proofs.drop extras.length :=
  Proofs.first_witness ready oldOk accepted children

/-- Recover the old clauses in order. Each row has exactly its source slice of
children, including slices of length zero. -/
theorem all_witness {ctx : Context} {extras : AllExtras} {old current : Goals}
    (ready : Level6.SourceContext ctx) (oldOk : goalsOk ctx old = true)
    (accepted : allOk extras old current = true) (children : GoalVector ctx current) :
    ∃ prior : GoalVector ctx old,
      let parts := partition extras.lengths children.proofs
      extras.lengths.sum = children.proofs.length ∧ parts.flatten = children.proofs ∧
        List.Forall₂ (fun row parent => RowWitness ctx extras.options row.1 row.2 parent)
          (old.zip parts) prior.proofs :=
  Proofs.all_witness ready oldOk accepted children

end Silmaril.Milawa.Level11.Split.Level7Adapter
