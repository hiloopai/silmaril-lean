module
public import Silmaril.Formats.Lemon.Semantics.Execution.Replay.Defs
import all Silmaril.Formats.Lemon.Semantics.Execution.Replay.Defs
import Silmaril.Proofs.Formats.Lemon.NormalizedReplay.Policy

namespace Silmaril.Proofs.Formats.Lemon.NormalizedReplay

open Silmaril.Formats.Lemon.Semantics
open Silmaril.Formats.Lemon.Semantics.Replay
open Silmaril.Formats.Lemon.Table (Grammar Lookahead RuleId effectiveLookup)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl PushQueries terminalLookup)

variable {data : Input} {grammar : Grammar}

private theorem lookup_map_values {K A B : Type} [BEq K] (f : A → B)
    (items : List (K × A)) (key : K) :
    (items.map fun (k, a) => (k, f a)).lookup key = (items.lookup key).map f := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨k, a⟩ := item
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp_all

private theorem lookup_membership {K V : Type} [BEq K] [LawfulBEq K]
    {rows : List (K × V)} {key : K} {value : V}
    (found : rows.lookup key = some value) : (key, value) ∈ rows := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp found
  simp

private theorem effective_map {A B : Type} (f : A → B) (direct : Lookahead → Option A)
    (fallback : List (String × String)) (wildcard : Option String) (default : A) (look : Lookahead) :
    effectiveLookup (fun key => (direct key).map f) fallback wildcard (f default) look =
      f (effectiveLookup direct fallback wildcard default look) := by
  have wildMap (keys : Option String) :
      (keys.bind ((fun key => (direct key).map f) ∘ Lookahead.token)).getD (f default) =
        f ((keys.bind (direct ∘ Lookahead.token)).getD default) := by
    cases keys with
    | none => rfl
    | some key => cases hit : direct (.token key) <;> simp [Function.comp_def, hit]
  cases hit : direct look with
  | some value => simp [effectiveLookup, hit]
  | none =>
    cases look with
    | eof => simp [effectiveLookup, hit]
    | token name =>
      cases mapped : fallback.lookup name with
      | none => simpa [effectiveLookup, hit, mapped] using wildMap wildcard
      | some key =>
        cases hit' : direct (.token key) with
        | none => simpa [effectiveLookup, hit, mapped, Function.comp_def, hit'] using wildMap wildcard
        | some value => simp [effectiveLookup, hit, mapped, Function.comp_def, hit']

private theorem empty_lookup {A : Type} (fallback : List (String × String))
    (wildcard : Option String) (default : A) (look : Lookahead) :
    effectiveLookup (fun _ => none) fallback wildcard default look = default := by
  cases look with
  | eof => rfl
  | token name =>
    cases direct : fallback.lookup name <;> cases wildcard <;>
      simp [effectiveLookup, Function.comp_def, direct]

private theorem state_inside {id : Nat} {row : StateRow} (h : data.state id = some row) :
    controlIndex (.lookup (.state id)) < data.limit := by
  unfold Input.state at h
  split at h <;> simp_all

private theorem pending_inside (domain : data.checkDomain grammar = true) {id : RuleId}
    {prod : Silmaril.Formats.Lemon.Table.Production} (h : production grammar id = some prod) :
    controlIndex (.lookup (.pending id)) < data.limit := by
  have mem := Array.mem_of_find?_eq_some h
  have same : prod.id = id := by simpa using Array.find?_some h
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp domain).2 prod (by simpa using mem)
  simpa [same] using checked

private theorem state_row (data : Input) (grammar : Grammar) (id : Nat) :
    data.row grammar (.lookup (.state id)) = (data.state id).map StateRow.policy := by
  by_cases bound : controlIndex (.lookup (.state id)) < data.limit
  · simp [Input.row, bound]
  · simp [Input.row, Input.state, bound]

private theorem state_selected {id : Nat} {row : StateRow} {look : Lookahead}
    (known : knownInput grammar look = true) (hit : data.state id = some row) :
    (data.select grammar (.lookup (.state id)) look).2 =
      terminalAction (effectiveLookup (fun key => row.direct.lookup key) grammar.fallback grammar.wildcard
        row.default look) := by
  simp only [Input.select, state_row, hit, selectRow, known, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Option.map_some, StateRow.policy]
  rw [← effective_map Prod.snd]
  simp only [lookup_map_values, Option.map_map, Function.comp_def]
  exact effective_map terminalAction (fun key => row.direct.lookup key) grammar.fallback grammar.wildcard
    row.default look

private theorem runtime_input (queries : PushQueries) (q : PushControl) (look : Lookahead) :
    queries.decide q (keyInput look) = queries.decideKey q look := by cases look <;> rfl

private theorem decision_eq (domain : data.checkDomain grammar = true) (q : PushControl)
    (look : Lookahead) :
    (data.queries grammar).decide q (keyInput look) = (data.policy grammar).decision q look := by
  rw [runtime_input, Policy.decision, select_eq]
  unfold PushQueries.decideKey
  have prodEq : (data.policy grammar).production = production grammar := rfl
  have queryProd : (data.queries grammar).production = production grammar := rfl
  have knownEq : (data.queries grammar).known = knownInput grammar := rfl
  rw [knownEq]
  cases known : knownInput grammar look with
  | false => simp [Input.select, selectRow, known]
  | true =>
    cases q with
    | invalid => simp [Input.select, selectRow, Input.row, known]
    | accept =>
      have ranges := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp domain).1).1).1
      have bound : 0 < data.limit := (of_decide_eq_true ranges).1
      simp [Input.select, selectRow, Input.row, controlIndex, known, bound, empty_lookup]
    | lookup control =>
      cases control with
      | pending id =>
        have terminal : (data.queries grammar).terminal (.pending id) look = some (.reduce id) := rfl
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, terminal, queryProd]
        cases hit : production grammar id with
        | none => simp [Input.select, selectRow, Input.row, known, hit]
        | some prod =>
          simp [Input.select, selectRow, Input.row, known, pending_inside domain hit, hit,
            empty_lookup, prodEq]
      | state id =>
        cases hit : data.state id with
        | none =>
          simp [Input.queries, terminalLookup, known, hit, Input.select, selectRow, state_row]
        | some row =>
          rw [state_selected known hit]
          let value := effectiveLookup (fun key => row.direct.lookup key) grammar.fallback grammar.wildcard
            row.default look
          have terminal : (data.queries grammar).terminal (.state id) look = some value := by
            simp [Input.queries, terminalLookup, known, hit, value]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, terminal, queryProd, prodEq]
          change _ = ((match terminalAction value with
            | .shift target => .shift target
            | .reduce id => match production grammar id with
              | some prod => .reduce id prod.rhs.size
              | none => .invalid
            | .accept => .accept
            | .error => .error
            | .invalid => .invalid) :
              Silmaril.Formats.Lemon.Runtime.Decision PushControl RuleId)
          cases value <;> rfl

private theorem effective_checked {A : Type} {check : A → Bool} {direct : Lookahead → Option A}
    {fallback : List (String × String)} {wildcard : Option String} {otherwise : A}
    (defaultCheck : check otherwise = true)
    (directCheck : ∀ {key cell}, direct key = some cell → check cell = true) (look : Lookahead) :
    check (effectiveLookup direct fallback wildcard otherwise look) = true := by
  rw [← effective_map check, defaultCheck]
  have directTrue (key : Lookahead) :
      (direct key).map check = (direct key).map (fun _ => true) := by
    cases h : direct key with
    | none => rfl
    | some cell => simp [directCheck h]
  simp only [directTrue]
  rw [effective_map (fun _ => true) direct fallback wildcard otherwise look]

private theorem state_targets (checks : ∀ i < data.limit, data.checkAt grammar i = true)
    {id : Nat} {row : StateRow} (found : data.state id = some row) :
    row.checkTargets (data.queries grammar).validTarget = true := by
  have checked := checks _ (state_inside found)
  rw [Input.checkAt, at_index] at checked
  simpa only [Input.checkTargets, found] using (Bool.and_eq_true_iff.mp checked).2

private theorem shift_valid (checks : ∀ i < data.limit, data.checkAt grammar i = true)
    (q : PushControl) (look : Lookahead) (target : PushControl)
    (chosen : ((data.policy grammar).select q look).2 = .shift target) :
    (data.queries grammar).validTarget target = true := by
  rw [select_eq] at chosen
  have known : knownInput grammar look = true := by
    cases h : knownInput grammar look with
    | true => rfl
    | false => simp [Input.select, selectRow, h] at chosen
  cases q with
  | invalid => simp [Input.select, selectRow, Input.row, known] at chosen
  | accept =>
    by_cases inside : controlIndex .accept < data.limit <;>
      simp [Input.select, selectRow, Input.row, known, inside, empty_lookup] at chosen
  | lookup control =>
    cases control with
    | pending rule =>
      by_cases inside : controlIndex (.lookup (.pending rule)) < data.limit
      · cases prod : production grammar rule <;>
          simp [Input.select, selectRow, Input.row, inside, known, prod, empty_lookup] at chosen
      · simp [Input.select, selectRow, Input.row, inside, known] at chosen
    | state id =>
      cases found : data.state id with
      | none => simp [Input.select, selectRow, state_row, found, known] at chosen
      | some row =>
        rw [state_selected known found] at chosen
        have parts := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (state_targets checks found)).1
        obtain ⟨defaultOk, directOk⟩ := parts
        let valid := (data.queries grammar).validTarget
        have directOk' {key cell} (h : row.direct.lookup key = some cell) : checkShift valid cell = true :=
          List.all_eq_true.mp directOk _ (lookup_membership h)
        have safe := effective_checked
          (direct := fun key => row.direct.lookup key)
          (fallback := grammar.fallback) (wildcard := grammar.wildcard)
          defaultOk (fun h => directOk' h) look
        generalize value : effectiveLookup (fun key => row.direct.lookup key) grammar.fallback
          grammar.wildcard row.default look = action at chosen safe
        cases action <;> simp_all [terminalAction, checkShift, valid]

private theorem goto_list {rows : List (String × Silmaril.Formats.Lemon.Table.Runtime.Decision)}
    (valid : ∀ cell ∈ rows, (gotoTarget cell.2).isSome = true) (lhs : String) :
    (rows.filterMap (fun cell => (gotoTarget cell.2).map (cell.1, ·))).lookup lhs =
      (rows.lookup lhs).bind gotoTarget := by
  induction rows with
  | nil => rfl
  | cons cell rest ih =>
    obtain ⟨key, act⟩ := cell
    have head := valid (key, act) (by simp)
    have tail := ih (fun entry mem => valid entry (List.mem_cons_of_mem _ mem))
    cases found : gotoTarget act with
    | none => simp [found] at head
    | some _ =>
      simp only [List.filterMap_cons, found, Option.map_some, List.lookup_cons]
      split <;> simp_all

private theorem goto_valid (checks : ∀ i < data.limit, data.checkAt grammar i = true)
    (q : PushControl) (lhs : String) (target : PushControl)
    (chosen : (data.policy grammar).goto q lhs = some target) :
    (data.queries grammar).gotoLhs q lhs = target ∧
      (data.queries grammar).validTarget target = true := by
  rw [goto_eq] at chosen
  cases q with
  | invalid => simp [Input.goto, Input.row] at chosen
  | accept =>
    unfold Input.goto Input.row at chosen
    split at chosen <;> simp at chosen
  | lookup ctrl =>
    cases ctrl with
    | pending rule =>
      by_cases inside : controlIndex (.lookup (.pending rule)) < data.limit
      · cases found : production grammar rule <;> simp [Input.goto, Input.row, inside, found] at chosen
      · simp [Input.goto, Input.row, inside] at chosen
    | state id =>
      cases found : data.state id with
      | none => simp [Input.goto, state_row, found] at chosen
      | some row =>
        have ⟨_, gotos⟩ := Bool.and_eq_true_iff.mp (state_targets checks found)
        have valid (cell : String × Silmaril.Formats.Lemon.Table.Runtime.Decision)
            (mem : cell ∈ row.gotos) : (gotoTarget cell.2).isSome = true := by
          have test := List.all_eq_true.mp gotos cell mem
          obtain ⟨_, action⟩ := cell
          cases g : gotoTarget action <;> simp_all
        simp only [Input.goto, state_row, found, Option.map_some, Option.bind_some,
          StateRow.policy, goto_list valid] at chosen
        cases cell : row.gotos.lookup lhs with
        | none => simp [cell] at chosen
        | some action =>
          have result : gotoTarget action = some target := by simpa [cell] using chosen
          have test := List.all_eq_true.mp gotos _ (lookup_membership cell)
          have safe : (data.queries grammar).validTarget target = true := by
            simpa [result] using test
          refine ⟨?_, safe⟩
          cases action <;> simp_all [PushQueries.gotoLhs, Input.queries, gotoTarget]

public theorem queries_agree (domain : data.checkDomain grammar = true)
    (checks : ∀ i < data.limit, data.checkAt grammar i = true) :
    QueryAgreement (data.queries grammar) (data.policy grammar) where
  initial := rfl
  decide := decision_eq domain
  production _ _ h := h
  shiftValid := shift_valid checks
  goto q id prod target shape jump := by
    have selected := goto_valid checks q prod.lhs target jump
    have exactShape : (data.queries grammar).production id = some prod := shape
    simpa [PushQueries.goto, exactShape] using selected

end Silmaril.Proofs.Formats.Lemon.NormalizedReplay
