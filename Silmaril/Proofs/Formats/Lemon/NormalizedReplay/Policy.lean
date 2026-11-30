module
public import Silmaril.Formats.Lemon.Semantics.Execution.Replay.Defs
import all Silmaril.Formats.Lemon.Semantics.Execution.Replay.Defs

namespace Silmaril.Proofs.Formats.Lemon.NormalizedReplay

open Silmaril.Formats.Lemon.Semantics
open Silmaril.Formats.Lemon.Semantics.Replay
open Silmaril.Formats.Lemon.Table (Grammar Key Lookahead Slot)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl)

variable {data : Input} {grammar : Grammar}

public theorem index_at (i : Nat) : controlIndex (controlOfIndex i) = i := by
  unfold controlOfIndex
  split
  · simp [controlIndex, *]
  split
  · simp [controlIndex, *]
  split <;> simp only [controlIndex] <;> omega

public theorem at_index (q : PushControl) : controlOfIndex (controlIndex q) = q := by
  cases q with
  | accept => rfl
  | invalid => rfl
  | lookup ctrl =>
    cases ctrl with
    | state id =>
      have even : (2 * id + 2) % 2 = 0 := by omega
      simp [controlOfIndex, controlIndex, even,
        show 2 * id + 2 ≠ 1 by omega]
    | pending rule =>
      cases rule with
      | mk id =>
        have second : (2 * id + 3) / 2 - 1 = id := by omega
        simp [controlOfIndex, controlIndex, second,
          show 2 * id + 3 ≠ 1 by omega]

private theorem rows_mem {q : PushControl} {row : Row PushControl} :
    (q, row) ∈ data.rows grammar ↔ data.row grammar q = some row := by
  unfold Input.rows
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, _, matchRow⟩
    cases h : data.row grammar (controlOfIndex i) with
    | none => simp [h] at matchRow
    | some actual =>
      simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at matchRow
      rw [← matchRow.1, ← matchRow.2]
      exact h
  · intro hit
    have bound : controlIndex q < data.limit := by
      unfold Input.row at hit
      split at hit <;> simp_all
    exact ⟨controlIndex q, List.mem_range.mpr bound, by simp [at_index, hit]⟩

private theorem lookup_defined {Q V : Type} [DecidableEq Q] {entries : List (Q × V)}
    {key : Q} {found : Option V}
    (mem : ∀ value, (key, value) ∈ entries ↔ found = some value) :
    entries.lookup key = found := by
  cases hit : entries.lookup key with
  | some value =>
    obtain ⟨_, _, split, _⟩ := List.lookup_eq_some_iff.mp hit
    exact ((mem value).mp (by simp [split])).symm
  | none =>
    cases found with
    | none => rfl
    | some value =>
      have bad := List.lookup_eq_none_iff.mp hit (key, value) ((mem value).mpr rfl)
      simp at bad

public theorem lookup_row (data : Input) (grammar : Grammar) (q : PushControl) :
    @List.lookup _ _ instBEqOfDecidableEq q (data.policy grammar).rows = data.row grammar q :=
  @lookup_defined _ _ _ _ _ _ (fun _ => rows_mem)

public theorem goto_eq (data : Input) (grammar : Grammar) (q : PushControl) (lhs : String) :
    (data.policy grammar).goto q lhs = data.goto grammar q lhs := by
  unfold Policy.goto Input.goto
  rw [lookup_row]

public theorem select_eq (data : Input) (grammar : Grammar) (q : PushControl) (look : Lookahead) :
    (data.policy grammar).select q look = data.select grammar q look := by
  unfold Policy.select Input.select
  rw [lookup_row]
  rfl

private theorem edge_mem {src dst : PushControl} {key : Key} :
    (src, key, dst) ∈ data.edges ↔ (src, key) ∈ data.predecessors dst := by
  unfold Input.edges
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, _, entry⟩
    obtain ⟨⟨source, label⟩, mem, equal⟩ := List.mem_map.mp entry
    simp only [Prod.mk.injEq] at equal
    obtain ⟨rfl, rfl, rfl⟩ := equal
    exact mem
  · intro mem
    have bound : controlIndex dst < data.limit := by
      unfold Input.predecessors at mem
      split at mem <;> simp_all
    refine ⟨controlIndex dst, List.mem_range.mpr bound, ?_⟩
    rw [at_index]
    exact List.mem_map.mpr ⟨(src, key), mem, rfl⟩

private theorem hasEdge_eq (data : Input) (grammar : Grammar)
    (src : PushControl) (key : Key) (dst : PushControl) :
    (data.policy grammar).hasEdge (src, key, dst) = data.hasEdge src key dst := by
  apply Bool.eq_iff_iff.mpr
  simp only [Policy.hasEdge, Input.hasEdge, Input.policy, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, mem, rfl⟩
    exact ⟨_, edge_mem.mp mem, rfl⟩
  · rintro ⟨_, mem, rfl⟩
    exact ⟨_, edge_mem.mpr mem, rfl⟩

private theorem liveTop_eq (data : Input) (grammar : Grammar) (q : PushControl) :
    (data.policy grammar).liveTop q =
      (decide (q = .lookup (.state 0)) || !(data.predecessors q).isEmpty) := by
  apply Bool.eq_iff_iff.mpr
  have initial : (data.policy grammar).initial = .lookup (.state 0) := rfl
  have edges : (data.policy grammar).edges = data.edges := rfl
  simp only [Policy.liveTop, initial, edges, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  apply or_congr_right
  constructor
  · rintro ⟨⟨src, key, dst⟩, mem, eq⟩
    dsimp at eq
    subst dst
    intro none
    have has := edge_mem.mp mem
    simp [none] at has
  · intro nonempty
    cases found : data.predecessors q with
    | nil => exact False.elim (nonempty found)
    | cons entry entries =>
      obtain ⟨src, key⟩ := entry
      exact ⟨(src, key, q), edge_mem.mpr (by simp [found]), rfl⟩

private theorem window_eq (data : Input) (grammar : Grammar) (lhs : String)
    (slots : List Slot) (q : PushControl) :
    (data.policy grammar).checkWindow lhs slots q = data.checkWindow grammar lhs slots q := by
  induction slots generalizing q with
  | nil => simp [Policy.checkWindow, Input.checkWindow, goto_eq]
  | cons slot slots ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [Policy.checkWindow, Input.checkWindow, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true]
    change (_ ∧ ∀ e ∈ data.edges, _) ↔ _
    simp only [Input.policy] at ⊢
    change (_ ∧ ∀ e ∈ data.edges, (if e.2.2 = q then
      decide (matchesSlot slot e.2.1) && (data.policy grammar).checkWindow lhs slots e.1
      else true) = true) ↔ _
    apply and_congr_right
    intro _
    constructor
    · intro checked entry mem
      obtain ⟨src, key⟩ := entry
      have h := checked _ (edge_mem.mpr mem)
      simpa [ih] using h
    · intro checked entry mem
      obtain ⟨src, key, dst⟩ := entry
      by_cases eq : dst = q
      · subst dst
        simpa [ih] using checked _ (edge_mem.mp mem)
      · simp [eq]

private theorem cell_eq (data : Input) (grammar : Grammar)
    (q : PushControl) (cell : Option Lookahead × Action PushControl) :
    (data.policy grammar).checkCell q cell = data.checkCell grammar q cell := by
  obtain ⟨key, act⟩ := cell
  cases act with
  | shift target =>
    cases key with
    | none => rfl
    | some look => cases look <;> simp [Policy.checkCell, Input.checkCell, hasEdge_eq]
  | reduce id =>
    cases key with
    | none =>
      simp only [Policy.checkCell, Input.checkCell, liveTop_eq, window_eq]
      rfl
    | some look =>
      cases look <;> simp only [Policy.checkCell, Input.checkCell, liveTop_eq, window_eq] <;> rfl
  | accept | error | invalid => cases key <;> first | rfl | rename_i look; cases look <;> rfl

private theorem row_of_check {q : PushControl} {row : Row PushControl}
    (found : data.row grammar q = some row) (checked : data.checkRow grammar q = true) :
    (data.policy grammar).checkRow q row = true := by
  have productionEq : (data.policy grammar).production = production grammar := rfl
  have foldEq (lhs : String) :
      (data.policy grammar).fold q lhs = data.fold q lhs := rfl
  simpa only [Input.checkRow, found, Policy.checkRow, cell_eq, hasEdge_eq, Policy.gotoLabel,
    productionEq, foldEq] using checked

private theorem root_of_check {src dst : PushControl} {key : Key}
    (edge : (src, key, dst) ∈ data.edges) (checked : data.checkRoots grammar dst = true) :
    (data.policy grammar).checkRoot (src, key, dst) = true := by
  have initial : (data.policy grammar).initial = .lookup (.state 0) := rfl
  have grammarEq : (data.policy grammar).grammar = grammar := rfl
  by_cases start : src = .lookup (.state 0)
  · simp only [Policy.checkRoot, initial, start, ↓reduceIte, select_eq, grammarEq]
    cases decision : (data.select grammar dst .eof).2 <;> try rfl
    have all := List.all_eq_true.mp (by simpa only [Input.checkRoots, decision, ↓reduceIte]
      using checked) (src, key) (edge_mem.mp edge)
    simpa only [start, ↓reduceIte] using all
  · simp [Policy.checkRoot, initial, start]

public theorem policy_checked (checks : ∀ i < data.limit, data.checkAt grammar i = true) :
    (data.policy grammar).check = true := by
  simp only [Policy.check, Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro entry mem
    obtain ⟨q, row⟩ := entry
    have found := rows_mem.mp mem
    have bound : controlIndex q < data.limit := by
      unfold Input.row at found
      split at found <;> simp_all
    exact row_of_check found (by
      have atRow := checks (controlIndex q) bound
      rw [Input.checkAt, at_index] at atRow
      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp atRow).1).1)
  · intro entry edge
    obtain ⟨src, key, dst⟩ := entry
    have has := edge_mem.mp edge
    have bound : controlIndex dst < data.limit := by
      unfold Input.predecessors at has
      split at has <;> simp_all
    exact root_of_check edge (by
      have atRoot := checks (controlIndex dst) bound
      rw [Input.checkAt, at_index] at atRoot
      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp atRoot).1).2)

public theorem check_at_of_blocks {n : Nat}
    (covered : data.limit ≤ 128 * n) (checked : data.checkBlocks grammar n = true)
    (i : Nat) (inside : i < data.limit) : data.checkAt grammar i = true := by
  have lt : i < 128 * n := Nat.lt_of_lt_of_le inside covered
  clear inside covered
  induction n with
  | zero => omega
  | succ n ih =>
    have parts := Bool.and_eq_true_iff.mp checked
    by_cases earlier : i < 128 * n
    · exact ih parts.1 earlier
    · apply List.all_eq_true.mp parts.2 i
      exact List.mem_range'.mpr ⟨i - 128 * n, by omega, by omega⟩

end Silmaril.Proofs.Formats.Lemon.NormalizedReplay
