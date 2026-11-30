module
public import Silmaril.Formats.Lemon.Semantics.Execution.Agreement.Defs
import Std.Data.HashMap.Lemmas

namespace Silmaril.Proofs.Formats.Lemon

open Silmaril.Formats.Lemon.Semantics
open Silmaril.Formats.Lemon.Table (Lookahead Production RuleId)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl PushTable PushQueries Tables terminalLookup)

variable {table : PushTable} {policy : Policy PushControl}

private theorem input_mem {look : Lookahead} :
    look ∈ policy.inputs ↔ knownInput policy.grammar look = true := by
  cases look <;> simp [Policy.inputs, knownInput]

private theorem runtime_alphabet (checked : Agreement.checkAlphabet table policy = true)
    (look : Lookahead) : table.tables.codes.contains (.terminal look) = knownInput policy.grammar look := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hit
    have mem := Std.HashMap.mem_keys.mpr (Std.HashMap.contains_iff_mem.mp hit)
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 _ mem
  · intro hit
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 _ (input_mem.mpr hit)

private theorem select_outside {Q : Type} [DecidableEq Q] (policy : Policy Q)
    {q : Q} (outside : q ∉ policy.rows.map Prod.fst) (look : Lookahead) :
    policy.select q look = (none, .invalid) := by
  have miss : policy.rows.lookup q = none := by
    apply List.lookup_eq_none_iff.mpr
    intro row mem
    have notEq : q ≠ row.1 := by
      intro equal
      exact outside (List.mem_map.mpr ⟨row, mem, equal.symm⟩)
    simpa using notEq
  simp [Policy.select, selectRow, miss]

private theorem policy_outside {q : PushControl} (outside : q ∉ Agreement.controls table policy)
    (look : Lookahead) : policy.select q look = (none, .invalid) :=
  select_outside policy (fun mem => outside (List.mem_cons_of_mem _
    (List.mem_append_right _ mem))) look

private theorem runtime_outside {q : PushControl} (outside : q ∉ Agreement.controls table policy)
    (look : Lookahead) : table.decide q (keyInput look) = .invalid := by
  cases q with
  | accept => exact False.elim (outside (by simp [Agreement.controls]))
  | invalid => cases look <;> simp [PushTable.decide, PushTable.queries, PushQueries.decide, PushQueries.decideKey, keyInput]
  | lookup control =>
    cases control with
    | state id =>
      have bound : table.tables.rows.size ≤ id := by
        apply Nat.le_of_not_lt
        intro h
        apply outside
        apply List.mem_cons_of_mem
        apply List.mem_append_left
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨id, List.mem_range.mpr h, rfl⟩
      have miss : table.tables.rows[id]? = none := Array.getElem?_eq_none_iff.mpr bound
      cases look <;> simp [PushTable.decide, PushTable.queries, PushQueries.decide, PushQueries.decideKey,
        keyInput, Tables.terminal, terminalLookup, miss]
    | pending rule =>
      have absent : rule ∉ table.productions := by
        intro h
        apply outside
        apply List.mem_cons_of_mem
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨rule, Std.HashMap.mem_keys.mpr h, rfl⟩
      have miss : table.productions[rule]? = none := Std.HashMap.getElem?_eq_none absent
      cases look <;> simp [PushTable.decide, PushTable.queries, PushQueries.decide, PushQueries.decideKey,
        keyInput, Tables.terminal, terminalLookup, miss]

private theorem checked_cell
    (checked : (Agreement.controls table policy).all (Agreement.checkRow table policy) = true)
    {q : PushControl} {look : Lookahead} (member : q ∈ Agreement.controls table policy)
    (known : knownInput policy.grammar look = true) : Agreement.checkDecision table policy q look = true :=
  List.all_eq_true.mp (List.all_eq_true.mp checked q member) look (input_mem.mpr known)

private theorem checked_decide (alphabet : Agreement.checkAlphabet table policy = true)
    (checked : (Agreement.controls table policy).all (Agreement.checkRow table policy) = true)
    (q : PushControl) (look : Lookahead) :
    table.decide q (keyInput look) = policy.decision q look := by
  cases known : knownInput policy.grammar look with
  | true =>
    by_cases member : q ∈ Agreement.controls table policy
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp (checked_cell checked member known)).1
    · rw [runtime_outside member]
      simp [Policy.decision, policy_outside member look]
  | false =>
    have gate := (runtime_alphabet alphabet look).trans known
    cases look <;> simp_all [PushTable.decide, PushTable.queries, PushQueries.decide, PushQueries.decideKey,
      keyInput, Policy.decision, Policy.select, selectRow]

private theorem checked_shift
    (checked : (Agreement.controls table policy).all (Agreement.checkRow table policy) = true)
    (q : PushControl) (look : Lookahead) (target : PushControl)
    (shift : (policy.select q look).2 = .shift target) : table.validTarget target = true := by
  have known : knownInput policy.grammar look = true := by
    cases h : knownInput policy.grammar look with
    | true => rfl
    | false => simp [Policy.select, selectRow, h] at shift
  have mem : q ∈ Agreement.controls table policy := by
    by_cases yes : q ∈ Agreement.controls table policy
    · exact yes
    · simp [policy_outside yes look] at shift
  simpa [shift] using (Bool.and_eq_true_iff.mp (checked_cell checked mem known)).2

private theorem checked_production
    (checked : policy.grammar.rules.all (fun prod => decide (table.productions[prod.id]? = some prod)) =
      true)
    {id : RuleId} {prod : Production} (found : policy.production id = some prod) :
    table.productions[id]? = some prod := by
  have mem := Array.mem_of_find?_eq_some found
  have same : prod.id = id := by simpa using Array.find?_some found
  rw [← same]
  exact of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp checked prod mem)

private theorem lookup_mem {K V : Type} [BEq K] [LawfulBEq K] {items : List (K × V)}
    {key : K} {value : V} (h : items.lookup key = some value) : (key, value) ∈ items := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem goto_mem {Q : Type} [DecidableEq Q] (policy : Policy Q)
    {q : Q} {lhs : String} {target : Q} (found : policy.goto q lhs = some target) :
    ∃ row, (q, row) ∈ policy.rows ∧ (lhs, target) ∈ row.gotos := by
  cases hit : policy.rows.lookup q with
  | none => simp [Policy.goto, hit] at found
  | some row =>
    have cell : row.gotos.lookup lhs = some target := by simpa [Policy.goto, hit] using found
    exact ⟨row, lookup_mem hit, lookup_mem cell⟩

private theorem checked_goto (checked : Agreement.checkGotos table policy = true)
    {q : PushControl} {lhs : String} {target : PushControl} (found : policy.goto q lhs = some target) :
    table.gotoLhs q lhs = target ∧ table.validTarget target = true := by
  obtain ⟨row, rowMem, cellMem⟩ := goto_mem policy found
  have rowCheck := List.all_eq_true.mp checked _ rowMem
  have result := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rowCheck _ cellMem)
  exact ⟨of_decide_eq_true result.1, result.2⟩

public theorem agreement_of_check (checked : Agreement.check table policy = true) :
    Agreement table policy := by
  simp only [Agreement.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨initial, alphabet⟩, decisions⟩, production⟩, gotos⟩ := checked
  exact {
    initial
    decide := checked_decide alphabet decisions
    production := fun _ _ => checked_production production
    shiftValid := checked_shift decisions
    goto := fun _ id prod _ found jump => by
      have shape : table.queries.production id = some prod := checked_production production found
      simpa [PushTable.goto, PushQueries.goto, shape] using checked_goto gotos jump }

end Silmaril.Proofs.Formats.Lemon
