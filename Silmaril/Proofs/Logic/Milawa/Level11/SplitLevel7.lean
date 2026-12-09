module

public import Batteries.Data.List.Basic
public import Silmaril.Logic.Milawa.Level11.Split.Level7.Defs
import Silmaril.Logic.Milawa.Level11.Split.Thms
import Silmaril.Logic.Milawa.Level11.Goals.Partitions.Thms
import Silmaril.Logic.Milawa.ClauseRules.Level7.Thms
import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.Level11.Split.Level7Adapter.Proofs

open Level1 (Appeal)

theorem sourceFacts_of_level6 {ctx : Context} (ready : Level6.SourceContext ctx) :
    SourceFacts ctx :=
  ⟨fun f m => ready.hasAxiom f (ClauseRules.Level7.Source.splitAxiomGates_subset f m),
    fun f m => ready.hasTheorem f (ClauseRules.Level7.Source.splitTheoremGates_subset f m),
    ready.arities⟩

private theorem checkedPremise {ctx : Context} {proofs : List Appeal}
    (checked : Appeal.checkForest ctx proofs = true) :
    ∀ f ∈ proofs.map Appeal.claim, Level1.Derives ctx f := by
  induction proofs with
  | nil => simp
  | cons p ps ih =>
    have both := Bool.and_eq_true_iff.mp checked
    intro f m
    simp only [List.map_cons, List.mem_cons] at m
    rcases m with rfl | m
    · exact Level1.level_contract (Level1.accepts_iff.mpr ⟨both.1, rfl⟩)
    · exact ih both.2 f m

private theorem rowWitness {ctx : Context} (ready : Level6.SourceContext ctx)
    (options : Options) {clause : Clause} (arity : goalsOk ctx [clause] = true)
    (children : GoalVector ctx (construction options clause).goals) :
    ∃ claim, ∃ parent : CheckedAppeal ctx claim, clauseFormula clause = some claim ∧
      RowWitness ctx options clause children.proofs parent.appeal := by
  have wellFormed : clause.all (termAt ctx) = true := by
    simp [goalsOk] at arity
    exact List.all_eq_true.mpr arity.2
  cases shape : clauseFormula clause with
  | none =>
    cases clause <;> simp [goalsOk, clauseFormula] at arity shape
  | some claim =>
    have ordered : ClauseRules.frontierFormulas
        (ClauseRules.Level7.residuals (lowerExtras options clause)) =
        some (children.proofs.map Appeal.claim) :=
      beq_iff_eq.mp children.matchesGoals_eq
    have accepted : ClauseRules.Level7.check ctx "CLAUSE.SPLIT-BLDR" claim
        (children.proofs.map Appeal.claim) (some (lowerExtras options clause)) = true :=
      ClauseRules.Level7.check_iff.mpr
        ⟨rfl, lowerExtras options clause, rfl, List.all_eq_true.mp wellFormed, shape, ordered⟩
    obtain ⟨proof, checked⟩ := ClauseRules.Level7.check_witness ready accepted
      (checkedPremise children.checked)
    obtain ⟨valid, eq⟩ := Level1.accepts_iff.mp checked
    exact ⟨claim, ⟨proof, eq, valid⟩, rfl, ⟨eq.symm ▸ accepted, children.checked, valid⟩⟩

theorem first_witness {ctx : Context} {extras : FirstExtras} {old current : Goals}
    (ready : Level6.SourceContext ctx) (oldOk : goalsOk ctx old = true)
    (accepted : firstOk extras old current = true) (children : GoalVector ctx current) :
    ∃ prior : GoalVector ctx old, ∃ clause tail parent, old = clause :: tail ∧
      RowWitness ctx extras.options clause (children.proofs.take extras.length) parent ∧
      prior.proofs = parent :: children.proofs.drop extras.length := by
  obtain ⟨clause, tail, rfl, _, len, prefixEq, suffixEq⟩ :=
    (first_iff construction extras old current).mp accepted
  have shape : current = (construction extras.options clause).goals ++ tail := by
    rw [← prefixEq, ← suffixEq, List.take_append_drop]
  subst current
  have clauseOk : goalsOk ctx [clause] = true := by
    simpa [goalsOk] using (Bool.and_eq_true_iff.mp oldOk).1
  let rows := children.split (construction extras.options clause).goals tail
  have ⟨takeEq, dropEq⟩ := GoalVector.split_proofs
    (front := (construction extras.options clause).goals) (back := tail) children
  obtain ⟨claim, parent, formula, witness⟩ := rowWitness ready extras.options clauseOk rows.1
  rw [takeEq, ← len] at witness
  refine ⟨GoalVector.push formula parent rows.2, clause, tail, parent.appeal, rfl, witness, ?_⟩
  change parent.appeal :: rows.2.proofs = _
  rw [dropEq, ← len]

private theorem rowsWitness {ctx : Context} (ready : Level6.SourceContext ctx) (options : Options)
    (old : Goals) (oldOk : goalsOk ctx old = true)
    (children : GoalVector ctx (old.map (fun clause => (construction options clause).goals)).flatten) :
    ∃ prior : GoalVector ctx old,
      List.Forall₂ (fun row parent => RowWitness ctx options row.1 row.2 parent)
        (old.zip (partition ((old.map fun clause => (construction options clause).goals).map
          List.length) children.proofs)) prior.proofs := by
  induction old with
  | nil => exact ⟨⟨[], rfl, rfl⟩, .nil⟩
  | cons clause tail ih =>
    have oldParts := Bool.and_eq_true_iff.mp oldOk
    have clauseOk : goalsOk ctx [clause] = true := by simpa [goalsOk] using oldParts.1
    let front := (construction options clause).goals
    let back := (tail.map fun c => (construction options c).goals).flatten
    let rows := children.split front back
    have ⟨takeEq, dropEq⟩ := GoalVector.split_proofs (front := front) (back := back) children
    obtain ⟨claim, parent, formula, first⟩ := rowWitness ready options clauseOk rows.1
    obtain ⟨parents, rest⟩ := ih oldParts.2 rows.2
    rw [takeEq] at first
    rw [dropEq] at rest
    exact ⟨GoalVector.push formula parent parents, .cons first rest⟩

theorem all_witness {ctx : Context} {extras : AllExtras} {old current : Goals}
    (ready : Level6.SourceContext ctx) (oldOk : goalsOk ctx old = true)
    (accepted : allOk extras old current = true) (children : GoalVector ctx current) :
    ∃ prior : GoalVector ctx old,
      let parts := partition extras.lengths children.proofs
      extras.lengths.sum = children.proofs.length ∧ parts.flatten = children.proofs ∧
        List.Forall₂ (fun row parent => RowWitness ctx extras.options row.1 row.2 parent)
          (old.zip parts) prior.proofs := by
  obtain ⟨_, len, shape⟩ := (all_iff construction extras old current).mp accepted
  simp only [splitList, List.map_map, Function.comp_def] at len shape
  let groups := old.map fun clause => (construction extras.options clause).goals
  have lengths : extras.lengths = groups.map List.length := by
    simpa only [groups, List.map_map, Function.comp_def] using len
  change current = groups.flatten at shape
  subst current
  obtain ⟨prior, ordered⟩ := rowsWitness ready extras.options old oldOk children
  rw [lengths]
  exact ⟨prior, partition_length_guard groups children,
    (partition_matches groups children).2, ordered⟩

end Silmaril.Milawa.Level11.Split.Level7Adapter.Proofs
