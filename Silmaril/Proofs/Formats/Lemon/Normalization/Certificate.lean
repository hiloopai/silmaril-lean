module
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Defs

namespace Silmaril.Proofs.Formats.Lemon.Normalization

open Silmaril.Formats.Lemon.Table
open Silmaril.Formats.Lemon.Table.Runtime (Decision PushControl)
open Silmaril.Formats.Lemon.Table.Runtime.Normalization
open Silmaril.Formats.Lemon.Semantics.Replay (Input StateRow production controlIndex)

public theorem state_order_of_checks {order : StateOrder} {count : Nat}
    (shape : order.checkShape count = true)
    (roundtrips : ∀ index < count, order.checkIndex index = true) : order.Exact count := by
  obtain ⟨runtime, source, initial⟩ := of_decide_eq_true shape
  exact ⟨⟨runtime, source⟩, initial,
    fun index bound => (of_decide_eq_true (roundtrips index bound)).1,
    fun index bound => (of_decide_eq_true (roundtrips index bound)).2⟩

public theorem state_order_of_check {order : StateOrder} {count : Nat}
    (checked : order.check count = true) : order.Exact count := by
  obtain ⟨shape, indices⟩ := Bool.and_eq_true_iff.mp checked
  exact state_order_of_checks shape fun index bound =>
    List.all_eq_true.mp indices index (List.mem_range.mpr bound)

private theorem index_covered {order : StateOrder} {size count index : Nat}
    (inside : index < size) (bound : index < 32 * count)
    (checked : order.checkBlocks size count = true) : order.checkIndex index = true := by
  induction count with
  | zero => omega
  | succ count ih =>
    obtain ⟨earlier, current⟩ := Bool.and_eq_true_iff.mp checked
    by_cases prior : index < 32 * count
    · exact ih prior earlier
    · have member : index ∈ List.range' (32 * count) 32 :=
        List.mem_range'.mpr ⟨index - 32 * count, by omega, by omega⟩
      simpa only [inside, ↓reduceIte] using List.all_eq_true.mp current index member

public theorem state_order_of_blocks {order : StateOrder} {size count : Nat}
    (shape : order.checkShape size = true) (covered : size ≤ 32 * count)
    (checked : order.checkBlocks size count = true) : order.Exact size :=
  state_order_of_checks shape fun _ inside =>
    index_covered inside (Nat.lt_of_lt_of_le inside covered) checked

public theorem relabel_at {order : StateOrder} {source : Array (List LogicalCell)}
    (exactOrder : order.Exact source.size) {index runtime : Nat}
    (target : order.toRuntime[index]? = some runtime) :
    (order.relabel source)[runtime]? =
      source[index]?.map (List.map fun (key, action) => (key, order.relabelAction action)) := by
  have bound := (Array.getElem?_eq_some_iff.mp target).choose
  rw [exactOrder.sizes.1] at bound
  have original := exactOrder.forward index bound
  rw [target] at original
  change order.toSource[runtime]? = some index at original
  simp [StateOrder.relabel, original, getElem?_pos source index bound]

public theorem relabel_get (order : StateOrder) (source : Array (List LogicalCell))
    (lookup : Nat → Option (List LogicalCell)) (lookup_eq : ∀ i, source[i]? = lookup i) :
    (fun index => (order.relabel source)[index]?) = order.rowAt lookup := by
  funext index
  simp only [StateOrder.relabel, StateOrder.rowAt, Array.getElem?_map, lookup_eq]

private theorem fold_max_bounds (values : List Nat) (initial : Nat) :
    initial ≤ values.foldl max initial ∧
      ∀ v ∈ values, v ≤ values.foldl max initial := by
  induction values generalizing initial with
  | nil => simp
  | cons value rest ih =>
    obtain ⟨bound, tail⟩ := ih (max initial value)
    refine ⟨Nat.le_trans (Nat.le_max_left initial value) bound, ?_⟩
    intro v mem
    rcases List.mem_cons.mp mem with same | later
    · subst v
      exact Nat.le_trans (Nat.le_max_right initial value) bound
    · exact tail v later

private theorem fold_max_origin (values : List Nat) (initial : Nat) :
    values.foldl max initial = initial ∨ values.foldl max initial ∈ values := by
  induction values generalizing initial with
  | nil => exact .inl rfl
  | cons head rest ih =>
    change rest.foldl max (max initial head) = initial ∨
      rest.foldl max (max initial head) ∈ head :: rest
    rcases ih (max initial head) with equal | member
    · rw [equal]
      by_cases pick : head ≤ initial
      · exact .inl (Nat.max_eq_left pick)
      · exact .inr (List.mem_cons.mpr (.inl (Nat.max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge pick)))))
    · exact .inr (List.mem_cons_of_mem _ member)

public theorem default_choice_none {grammar : Grammar} {ordered : List LogicalCell} :
    defaultChoice grammar ordered = none ↔
      ordered.any (onWildcard grammar) = true ∨ eligibleRules grammar ordered = [] := by
  cases wildcard : ordered.any (onWildcard grammar) with
  | true => simp [defaultChoice, wildcard]
  | false =>
    simp only [defaultChoice, wildcard, Bool.false_eq_true, ↓reduceIte, false_or]
    let rules := eligibleRules grammar ordered
    let maximum := (rules.map (frequency rules)).foldl max 0
    change rules.find? (fun rival => frequency rules rival == maximum) = none ↔ rules = []
    constructor
    · intro miss
      cases present : rules with
      | nil => rfl
      | cons rule tail =>
        have member : rule ∈ rules := by simp [present]
        have positive : 0 < frequency rules rule :=
          List.countP_pos_iff.mpr ⟨rule, member, by simp⟩
        have bound : frequency rules rule ≤ maximum :=
          (fold_max_bounds _ 0).2 _ (List.mem_map.mpr ⟨rule, member, rfl⟩)
        rcases fold_max_origin (rules.map (frequency rules)) 0 with zero | origin
        · change maximum = 0 at zero
          omega
        · obtain ⟨winner, mem, same⟩ := List.mem_map.mp origin
          exact False.elim ((List.find?_eq_none.mp miss winner mem) (beq_iff_eq.mpr same))
    · intro empty
      simp [empty]

public theorem default_choice_spec {grammar : Grammar} {ordered : List LogicalCell} {id : RuleId}
    (chosen : defaultChoice grammar ordered = some id) :
    ordered.any (onWildcard grammar) = false ∧
      let rules := eligibleRules grammar ordered
      (∀ rival ∈ rules, frequency rules rival ≤ frequency rules id) ∧
      ∃ before after, rules = before ++ id :: after ∧
        ∀ earlier ∈ before, frequency rules earlier < frequency rules id := by
  cases wildcard : ordered.any (onWildcard grammar) with
  | true => simp [defaultChoice, wildcard] at chosen
  | false =>
    refine ⟨rfl, ?_⟩
    let rules := eligibleRules grammar ordered
    let maximum := (rules.map (frequency rules)).foldl max 0
    have found : rules.find? (fun rival => frequency rules rival == maximum) = some id := by
      simpa [defaultChoice, wildcard, rules, maximum] using chosen
    obtain ⟨same, before, after, split, prior⟩ := List.find?_eq_some_iff_append.mp found
    have weight : frequency rules id = maximum := by simpa using same
    have upper (rival : RuleId) (mem : rival ∈ rules) : frequency rules rival ≤ maximum :=
      (fold_max_bounds _ 0).2 _ (List.mem_map.mpr ⟨rival, mem, rfl⟩)
    refine ⟨fun rival mem => by rw [weight]; exact upper rival mem, before, after, split, ?_⟩
    intro earlier mem
    have bound := upper earlier (by rw [split]; exact List.mem_append_left _ mem)
    have ne : frequency rules earlier ≠ maximum := by simpa using prior earlier mem
    change frequency rules earlier < frequency rules id
    omega

public theorem mem_residual_iff {selected : Option RuleId} {ordered : List LogicalCell}
    {key : Key} {action : Action} :
    (key, action) ∈ residual selected ordered ↔
      (key, action) ∈ ordered ∧ ∀ id, action = .reduce id → selected ≠ some id := by
  cases action <;> simp [residual, List.mem_filter, bne_iff_ne]

private theorem plain_goto {grammar : Grammar} {lookup : String → Option Decision}
    {rhs : String} {initial result : Decision} {steps : List FoldStep}
    (direct : isShiftReduce initial = false)
    (test : (steps.isEmpty && decide (result = initial)) = true) :
    GotoReplay grammar lookup rhs initial steps result := by
  obtain ⟨empty, h⟩ := Bool.and_eq_true_iff.mp test
  have equal : result = initial := of_decide_eq_true h
  cases steps with
  | nil => subst result; exact .plain direct
  | cons => simp at empty

public theorem goto_of_check {grammar : Grammar} {lookup : String → Option Decision}
    {rhs : String} {initial result : Decision} {steps : List FoldStep}
    (checked : checkGoto grammar lookup rhs initial steps result = true) :
    GotoReplay grammar lookup rhs initial steps result := by
  induction steps generalizing rhs initial result with
  | nil =>
    cases initial with
    | shiftReduce id =>
      cases found : production grammar id with
      | none => simp [checkGoto, found] at checked
      | some rule =>
        cases unit : unary rule with
        | true => simp [checkGoto, found, unit] at checked
        | false =>
          have equal : result = .reduce id := by simpa [checkGoto, found, unit] using checked
          subst result
          exact .pending found unit
    | shift | reduce | accept | error =>
      exact plain_goto (by rfl) (by simpa only [checkGoto] using checked)
  | cons step tail ih =>
    cases initial with
    | shiftReduce id =>
      cases found : production grammar id with
      | none => simp [checkGoto, found] at checked
      | some rule =>
        cases unit : unary rule with
        | false => simp [checkGoto, found, unit] at checked
        | true =>
          cases next : lookup rule.lhs with
          | none => simp [checkGoto, found, unit, next] at checked
          | some raw =>
            simp only [checkGoto, found, unit, ↓reduceIte, next, Bool.and_eq_true,
              decide_eq_true_eq] at checked
            obtain ⟨⟨idMatch, lhsMatch, shape, advance⟩, rest⟩ := checked
            have stepMatch : step = ⟨id, rule.lhs⟩ := by
              cases step
              simp_all only
            subst step
            have transparent : rule.hasCode = false := by
              simpa [unary, Bool.and_eq_true] using (Bool.and_eq_true_iff.mp unit).1
            exact .fold found transparent shape advance next (ih rest)
    | shift | reduce | accept | error =>
      exact plain_goto (by rfl) (by simpa only [checkGoto] using checked)

private theorem lookup_missing {K V : Type} [BEq K] [LawfulBEq K]
    {items : List (K × V)} {key : K} (absent : key ∉ items.map Prod.fst) :
    items.lookup key = none := by
  apply List.lookup_eq_none_iff.mpr
  intro entry mem
  have different : key ≠ entry.1 :=
    fun equal => absent (List.mem_map.mpr ⟨entry, mem, equal.symm⟩)
  simpa using different

private theorem cell_of_check {grammar : Grammar} {base : List (Key × Decision)}
    {folds : String → List FoldStep} {row : StateRow} {key : Key}
    (checked : checkCell grammar base folds row key = true) :
    cellImage grammar base folds row key := by
  cases raw : base.reverse.lookup key <;> cases out : namedAction row key <;>
    simp [checkCell, cellImage, raw, out] at checked ⊢
  cases key with
  | terminal _ => exact of_decide_eq_true checked
  | nonterminal _ => exact goto_of_check checked

private theorem cell_outside (grammar : Grammar) (base : List (Key × Decision))
    (folds : String → List FoldStep) (row : StateRow) (key : Key) (absent : key ∉ rowKeys base row) :
    cellImage grammar base folds row key := by
  have notBase : key ∉ base.reverse.map Prod.fst := by
    intro mem
    have member : key ∈ base.map Prod.fst := by simpa only [List.map_reverse, List.mem_reverse] using mem
    exact absent (List.mem_append_left _ (List.mem_append_left _ member))
  have raw := lookup_missing notBase
  cases key with
  | terminal look =>
    have notDirect : look ∉ row.direct.map Prod.fst := by
      intro mem
      obtain ⟨entry, found, equal⟩ := List.mem_map.mp mem
      exact absent (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨entry, found, congrArg Key.terminal equal⟩)))
    simp [cellImage, namedAction, raw, lookup_missing notDirect]
  | nonterminal lhs =>
    have notGoto : lhs ∉ row.gotos.map Prod.fst := by
      intro mem
      obtain ⟨entry, found, equal⟩ := List.mem_map.mp mem
      exact absent (List.mem_append_right _
        (List.mem_map.mpr ⟨entry, found, congrArg Key.nonterminal equal⟩))
    simp [cellImage, namedAction, raw, lookup_missing notGoto]

private theorem row_of_check (grammar : Grammar) (rows : Nat → Option PreparedRow)
    (data : Input) (index : Nat)
    (checked : checkRow grammar rows data index = true) : rowImage grammar rows data index := by
  cases found : data.state index with
  | none => simpa only [checkRow, rowImage, found] using checked
  | some row =>
    simp only [checkRow, rowImage, found, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      at checked ⊢
    refine ⟨checked.1, fun key => ?_⟩
    by_cases member : key ∈ rowKeys (substitutions rows ((rows index).getD default)) row
    · exact cell_of_check (checked.2 key member)
    · exact cell_outside _ _ _ _ _ member

private theorem order_of_check {symbols : List Key} {previous : Nat} {cells : List LogicalCell}
    (checked : checkOrder symbols previous cells = true) :
    (∀ cell ∈ cells, previous ≤ symbols.idxOf cell.1) ∧
      cells.Pairwise (fun left right => symbols.idxOf left.1 ≤ symbols.idxOf right.1) := by
  induction cells generalizing previous with
  | nil => simp
  | cons cell tail ih =>
    obtain ⟨key, action⟩ := cell
    simp only [checkOrder, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨head, rest⟩ := checked
    obtain ⟨lower, ordered⟩ := ih rest
    refine ⟨?_, List.pairwise_cons.mpr ⟨lower, ordered⟩⟩
    intro cell mem
    rcases List.mem_cons.mp mem with equal | later
    · simpa [equal] using head
    · exact Nat.le_trans head (lower cell later)

private theorem logical_row_of_check {grammar : Grammar} {symbols : List Key} {stateCount : Nat}
    {cells : List LogicalCell} (checked : checkLogicalRow grammar symbols stateCount cells = true) :
    LogicalRow grammar symbols stateCount cells := by
  obtain ⟨ordered, named⟩ := Bool.and_eq_true_iff.mp checked
  refine ⟨(order_of_check ordered).2, ?_⟩
  intro entry hit
  obtain ⟨key, action⟩ := entry
  obtain ⟨hasKey, valid⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp named (key, action) hit)
  refine ⟨by simpa using hasKey, ?_⟩
  cases action with
  | shift => exact of_decide_eq_true valid
  | reduce => exact valid
  | accept | error => trivial

public theorem range_of_check {grammar : Grammar} {symbols : List Key} {logical : Array (List LogicalCell)}
    {data : Input} {start count index : Nat} (checked : checkRange grammar symbols logical data start count = true)
    (lower : start ≤ index) (upper : index < start + count) (inside : index < logical.size) :
    LogicalRow grammar symbols logical.size logical[index] ∧
      rowImage grammar (prepare grammar logical) data index := by
  have member : index ∈ List.range' start count :=
    List.mem_range'.mpr ⟨index - start, by omega, by omega⟩
  have test := List.all_eq_true.mp checked index member
  simp only [inside, ↓reduceIte, getElem?_pos logical index inside, Option.any_some,
    Bool.and_eq_true] at test
  exact ⟨logical_row_of_check test.1, row_of_check _ _ _ _ test.2⟩

private theorem coverage {grammar : Grammar} {symbols : List Key} {logical : Array (List LogicalCell)}
    {data : Input} {count : Nat} (checked : checkBlocks grammar symbols logical data count = true)
    (index : Nat) (inside : index < logical.size) (bound : index < 32 * count) :
    LogicalRow grammar symbols logical.size logical[index] ∧
      rowImage grammar (prepare grammar logical) data index := by
  induction count with
  | zero => omega
  | succ count ih =>
    have parts := Bool.and_eq_true_iff.mp checked
    by_cases prior : index < 32 * count
    · exact ih parts.1 prior
    · exact range_of_check parts.2 (by omega) (by omega) inside

public theorem image_of_check {grammar : Grammar} {symbols : List Key}
    {logical : Array (List LogicalCell)} {data : Input} {count : Nat}
    (shape : checkShape logical.size symbols data = true)
    (folds : checkFoldScope data = true)
    (covered : logical.size ≤ 32 * count)
    (checked : checkBlocks grammar symbols logical data count = true) :
    Image grammar symbols logical data := by
  simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq] at shape
  have foldTests := Bool.and_eq_true_iff.mp folds
  refine ⟨shape, ?_, ?_, of_decide_eq_true foldTests.1, ?_⟩
  · intro index inside
    exact coverage checked index inside (Nat.lt_of_lt_of_le inside covered)
  · intro index later
    have tooLarge : ¬controlIndex (.lookup (.state index)) < data.limit := by
      simp only [controlIndex]
      have bound := shape.1.2
      omega
    simp [Input.state, tooLarge]
  · intro entry mem
    have valid := List.all_eq_true.mp foldTests.2 entry mem
    obtain ⟨⟨control, lhs⟩, steps⟩ := entry
    cases control with
    | accept | invalid => simp at valid
    | lookup control =>
      cases control with
      | pending _ => simp at valid
      | state index =>
        have parts := Bool.and_eq_true_iff.mp valid
        exact ⟨index, rfl, by simpa using parts.1, parts.2⟩

end Silmaril.Proofs.Formats.Lemon.Normalization
