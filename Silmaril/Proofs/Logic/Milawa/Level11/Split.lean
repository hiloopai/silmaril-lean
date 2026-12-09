module

public import Silmaril.Logic.Milawa.Level11.Split.Defs
import Silmaril.Logic.Milawa.Level11.Goals.Partitions.Thms

public section

namespace Silmaril.Milawa.Level11.Split.Proofs

open Level1 (Appeal)

theorem first_iff (split : Construction) (extras : FirstExtras) (old current : Goals) :
    firstSourceOk split extras old current = true ↔ FirstSourceGuard split extras old current := by
  cases old with
  | nil => simp [firstSourceOk, FirstSourceGuard]
  | cons clause tail =>
    simp only [firstSourceOk, Bool.and_eq_true, beq_iff_eq, and_assoc]
    constructor
    · rintro ⟨progress, len, rfl⟩
      refine ⟨clause, tail, rfl, progress, len, ?_, ?_⟩
      · simp [len]
      · simp [len]
    · rintro ⟨clause', tail', eq, progress, lengthEq, prefixEq, tailEq⟩
      cases eq
      exact ⟨progress, lengthEq, by rw [← prefixEq, ← tailEq, List.take_append_drop]⟩

theorem all_iff (split : Construction) (extras : AllExtras) (old current : Goals) :
    allSourceOk split extras old current = true ↔ AllSourceGuard split extras old current := by
  simp [allSourceOk, AllSourceGuard, List.any_eq_true, and_assoc]

theorem partition_flatten {α : Type} (groups : List (List α)) :
    partition (groups.map List.length) groups.flatten = groups := by
  induction groups with
  | nil => rfl
  | cons group tail ih => simp [partition, ih]

theorem partition_length_guard {ctx : Context} (groups : List Goals)
    (v : GoalVector ctx groups.flatten) : (groups.map List.length).sum = v.proofs.length := by
  rw [← List.length_flatten]
  exact v.proofs_length.symm

theorem partition_matches {ctx : Context} (groups : List Goals)
    (v : GoalVector ctx groups.flatten) :
    let parts := partition (groups.map List.length) v.proofs
    groups.mapM goalFormulas = some (parts.map (List.map Appeal.claim)) ∧
      parts.flatten = v.proofs := by
  induction groups with
  | nil =>
    have eq := beq_iff_eq.mp v.matchesGoals_eq
    cases ps : v.proofs with
    | nil => simp [partition]
    | cons first rest => simp [goalFormulas, ps] at eq
  | cons g gs ih =>
    let rows := v.split g gs.flatten
    have ⟨prefixEq, tailEq⟩ := GoalVector.split_proofs (front := g) (back := gs.flatten) v
    have prefixMatches := beq_iff_eq.mp rows.1.matchesGoals_eq
    obtain ⟨tailMatches, rest⟩ := ih rows.2
    rw [prefixEq] at prefixMatches
    rw [tailEq] at tailMatches rest
    have eq : (partition (List.map List.length gs) (v.proofs.drop g.length)).flatten =
        v.proofs.drop g.length := rest
    refine ⟨?_, ?_⟩
    · simp [partition, List.mapM_cons, prefixMatches, tailMatches]
    · simp [partition, eq, List.take_append_drop]

theorem first_complete {split : Construction} {ctx : Context} {extras : FirstExtras}
    {build : Builder} {old current : Goals}
    (ready : BuilderComplete split ctx extras.options build)
    (oldOk : goalsOk ctx old = true)
    (source : firstSourceOk split extras old current = true)
    (children : GoalVector ctx current) :
    ∃ prior, compileFirst split ctx extras build old current children = some prior ∧
      ∃ clause tail parent, old = clause :: tail ∧
        build clause (children.proofs.take extras.length) = some parent ∧
        prior.proofs = parent :: children.proofs.drop extras.length := by
  obtain ⟨clause, tail, rfl, _, len, first, rest⟩ := (first_iff split extras old current).mp source
  have shape : current = (split extras.options clause).goals ++ tail := by
    rw [← first, ← rest, List.take_append_drop]
  subst current
  have clauseOk : goalsOk ctx [clause] = true := by
    simpa [goalsOk] using (Bool.and_eq_true_iff.mp oldOk).1
  let goals := (split extras.options clause).goals
  let rows := children.split goals tail
  have ⟨prefixEq, tailEq⟩ := GoalVector.split_proofs (front := goals) (back := tail) children
  obtain ⟨claim, parent, formula, built⟩ := ready clause clauseOk rows.1
  rw [prefixEq] at built
  change build clause (children.proofs.take (split extras.options clause).goals.length) =
    some parent.appeal at built
  rw [← len] at built
  let checked := GoalVector.push formula parent rows.2
  have eq : checked.proofs = parent.appeal :: children.proofs.drop extras.length := by
    change parent.appeal :: rows.2.proofs = _
    rw [tailEq, len]
  obtain ⟨prior, found, priorEq⟩ :=
    GoalVector.check_complete checked.matchesGoals_eq checked.checked
  refine ⟨prior, ?_, clause, tail, parent.appeal, rfl, built, priorEq.trans eq⟩
  simpa [compileFirst, source, built, eq] using found

private theorem rebuildRows {split : Construction} {ctx : Context} {options : Options}
    {build : Builder} (ready : BuilderComplete split ctx options build)
    (old : Goals) (oldOk : goalsOk ctx old = true)
    (children : GoalVector ctx ((old.map fun c => (split options c).goals).flatten)) :
    ∃ prior : GoalVector ctx old,
      ((old.zip (partition ((old.map fun c => (split options c).goals).map List.length)
        children.proofs)).mapM fun (clause, proofs) => build clause proofs) = some prior.proofs := by
  induction old with
  | nil =>
    exact ⟨⟨[], rfl, rfl⟩, rfl⟩
  | cons clause tail ih =>
    have oldParts := Bool.and_eq_true_iff.mp oldOk
    have clauseOk : goalsOk ctx [clause] = true := by simpa [goalsOk] using oldParts.1
    let tailGoals := (tail.map fun c => (split options c).goals).flatten
    let rows := children.split (split options clause).goals tailGoals
    have ⟨prefixEq, tailEq⟩ :=
      GoalVector.split_proofs (front := (split options clause).goals) (back := tailGoals) children
    obtain ⟨claim, parent, formula, built⟩ := ready clause clauseOk rows.1
    obtain ⟨parents, builtTail⟩ := ih oldParts.2 rows.2
    rw [prefixEq] at built
    rw [tailEq] at builtTail
    refine ⟨GoalVector.push formula parent parents, ?_⟩
    simp only [List.map_cons, partition, List.zip_cons_cons, List.mapM_cons, built,
      builtTail, GoalVector.push]
    rfl

theorem all_complete {split : Construction} {ctx : Context} {extras : AllExtras}
    {build : Builder} {old current : Goals}
    (ready : BuilderComplete split ctx extras.options build)
    (oldOk : goalsOk ctx old = true)
    (source : allSourceOk split extras old current = true)
    (children : GoalVector ctx current) :
    ∃ prior, compileAll split ctx extras build old current children = some prior ∧
      ((old.zip (partition extras.lengths children.proofs)).mapM
        fun (clause, proofs) => build clause proofs) = some prior.proofs := by
  obtain ⟨_, len, shape⟩ := (all_iff split extras old current).mp source
  simp only [splitList, List.map_map, Function.comp_def] at len shape
  subst current
  obtain ⟨checked, compiled⟩ := rebuildRows ready old oldOk children
  simp only [List.map_map, Function.comp_def] at compiled
  rw [← len] at compiled
  obtain ⟨prior, found, eq⟩ :=
    GoalVector.check_complete checked.matchesGoals_eq checked.checked
  exact ⟨prior, by simpa [compileAll, source, compiled] using found, compiled.trans (congrArg some eq.symm)⟩

end Silmaril.Milawa.Level11.Split.Proofs
