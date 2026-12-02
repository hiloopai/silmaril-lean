module

public import Silmaril.Logic.Milawa.Level11.Elim.Defs

public section

namespace Silmaril.Milawa.Level11.Elim.Proofs

private theorem destructor_valid {fn : String} {args : Arguments} {name : String}
    (found : destructorVar fn args = some name) : variableName name = true := by
  unfold destructorVar at found
  split at found
  · split at found <;> simp_all
  · cases found

mutual
  private theorem destructed_valid (term : Term) : (destructed term).all variableName = true := by
    cases term with
    | call fn args =>
      rw [destructed]
      split
      · rename_i name found
        simp [destructor_valid found]
      · exact destructedArgs_valid args
    | var _ | quote _ | lambda _ _ _ => rfl

  private theorem destructedArgs_valid (args : Arguments) :
      (destructedArgs args).all variableName = true := by
    cases args with
    | nil => rfl
    | cons head tail => simp [destructedArgs, destructed_valid head, destructedArgs_valid tail]
end

private theorem backup_valid {term : Term} {name : String} (found : backup term = some name) :
    variableName name = true := by
  unfold backup at found
  split at found
  · split at found <;> simp_all
  · cases found

private theorem fold_valid (vars rest : List String) (first : String)
    (firstOk : variableName first = true) (restOk : rest.all variableName = true) :
    variableName (rest.foldl (fun best name =>
      if vars.count best < vars.count name then name else best) first) = true := by
  induction rest generalizing first with
  | nil => exact firstOk
  | cons head tail ih =>
    simp only [List.foldl_cons]
    apply ih
    · split
      · exact (Bool.and_eq_true_iff.mp restOk).1
      · exact firstOk
    · exact (Bool.and_eq_true_iff.mp restOk).2

private theorem choose_valid {clause : Clause} {name : String} (found : chooseVar clause = some name) :
    variableName name = true := by
  have ok : (clause.flatMap destructed).all variableName = true := by
    simp [List.all_flatMap, destructed_valid]
  cases eq : clause.flatMap destructed with
  | nil =>
    simp [chooseVar, eq] at found
    obtain ⟨term, _, backupEq⟩ := List.exists_of_findSome?_eq_some found
    exact backup_valid backupEq
  | cons first rest =>
    simp only [chooseVar, eq, Option.some.injEq] at found
    rw [← found]
    rw [eq] at ok
    exact fold_valid (first :: rest) rest first
      (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp ok).2

private theorem dedup_mem {name : String} {names : List String}
    (mem : name ∈ deduplicate names) : name ∈ names := by
  induction names with
  | nil => cases mem
  | cons head tail ih =>
    simp only [deduplicate] at mem
    split at mem
    · exact List.mem_cons_of_mem _ (ih mem)
    · exact List.mem_cons.mpr ((List.mem_cons.mp mem).imp id ih)

private theorem dedup_nodup (names : List String) : (deduplicate names).Nodup := by
  induction names with
  | nil => simp [deduplicate]
  | cons head tail ih =>
    simp only [deduplicate]
    split
    · exact ih
    · rename_i missing
      refine List.nodup_cons.mpr ⟨fun mem => missing ?_, ih⟩
      exact List.contains_iff_mem.mpr (dedup_mem mem)

private theorem pair_valid {forbidden candidates : List String} {a d : String}
    (valid : candidates.all variableName = true)
    (found : freshPair forbidden candidates = some (a, d)) :
    variableName a = true ∧ variableName d = true ∧
      a ∉ forbidden ∧ d ∉ forbidden ∧ a ≠ d := by
  unfold freshPair at found
  split at found
  · rename_i head next rest eq
    have pair := Option.some.inj found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    have headMem : head ∈ deduplicate (candidates.filter fun name => !forbidden.contains name) :=
      eq ▸ List.mem_cons_self
    have nextMem : next ∈ deduplicate (candidates.filter fun name => !forbidden.contains name) :=
      eq ▸ List.mem_cons_of_mem _ List.mem_cons_self
    have h := List.mem_filter.mp (dedup_mem headMem)
    have n := List.mem_filter.mp (dedup_mem nextMem)
    have nd := dedup_nodup (candidates.filter fun name => !forbidden.contains name)
    rw [eq] at nd
    refine ⟨List.all_eq_true.mp valid _ h.1, List.all_eq_true.mp valid _ n.1, ?_, ?_, ?_⟩
    · simpa using h.2
    · simpa using n.2
    · exact fun same => (List.nodup_cons.mp nd).1 (by simp [same])
  · cases found

private theorem lookup_valid {names : Names} {name : String} {candidates : List String}
    (valid : namesOk names = true) (found : names.lookup name = some candidates) :
    candidates.all variableName = true := by
  obtain ⟨left, right, eq, _⟩ := List.lookup_eq_some_iff.mp found
  have mem : (name, candidates) ∈ names := by simp [eq]
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid _ mem)).2

private theorem pick_valid {name : String} {forbidden : List String} {names : Names} {a d : String}
    (valid : namesOk names = true) (found : pickFresh name forbidden names = some (a, d)) :
    variableName a = true ∧ variableName d = true ∧
      a ∉ forbidden ∧ d ∉ forbidden ∧ a ≠ d := by
  have fromLookup {key : String}
      (h : (names.lookup key).bind (freshPair forbidden) = some (a, d)) :
      variableName a = true ∧ variableName d = true ∧
        a ∉ forbidden ∧ d ∉ forbidden ∧ a ≠ d := by
    obtain ⟨candidates, lookupEq, pairEq⟩ := Option.bind_eq_some_iff.mp h
    exact pair_valid (lookup_valid valid lookupEq) pairEq
  unfold pickFresh at found
  cases preferred : (names.lookup name).bind (freshPair forbidden) with
  | none => exact fromLookup (by simpa [preferred] using found)
  | some pair =>
    have eq : pair = (a, d) := by simpa [preferred] using found
    exact fromLookup (preferred.trans (congrArg some eq))

theorem selection_valid {names : Names} {clause : Clause} {choice : Selection}
    (valid : namesOk names = true) (found : select names clause = some choice) :
    variableName choice.name = true ∧ variableName choice.carName = true ∧
      variableName choice.cdrName = true ∧ choice.carName ∉ clause.flatMap freeVars ∧
      choice.cdrName ∉ clause.flatMap freeVars ∧ choice.carName ≠ choice.cdrName := by
  unfold select at found
  obtain ⟨name, chooseEq, h⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨⟨a, d⟩, pickEq, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  exact ⟨choose_valid chooseEq, pick_valid valid pickEq⟩

end Silmaril.Milawa.Level11.Elim.Proofs
