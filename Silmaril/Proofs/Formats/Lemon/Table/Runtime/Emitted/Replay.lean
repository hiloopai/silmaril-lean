module
public import Silmaril.Formats.Lemon.Table.Runtime.Emitted.Replay.Defs
import Silmaril.Proofs.Formats.Lemon.Table.Runtime.Emitted.SnapshotLookup
import Std.Data.HashMap.Lemmas

namespace Silmaril.Proofs.Formats.Lemon.Table.Runtime.Emitted.Replay

open Silmaril.Formats.Lemon.Table
open Silmaril.Formats.Lemon.Table.Runtime
open Silmaril.Formats.Lemon.Table.Runtime.Emitted
open Silmaril.Formats.Lemon.Semantics (knownInput)
open Silmaril.Formats.Lemon.Semantics.Replay (Input StateRow production controlIndex)

variable {snapshot : Snapshot} {grammar : Grammar} {data : Input}

private theorem code_mem (symbols : snapshot.symbols.toList.Nodup) (key : Key) :
    snapshot.tables.codes.contains key = true ↔ key ∈ snapshot.symbols.toList := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, symbol_codes snapshot symbols]
  calc
    ((snapshot.symbols.toList.zipIdx.lookup key).isSome = true) ↔
        ∃ p ∈ snapshot.symbols.toList.zipIdx, p.1 = key := by
      rw [show (snapshot.symbols.toList.zipIdx.lookup key).isSome = true ↔
        ↑(snapshot.symbols.toList.zipIdx.lookup key).isSome from Iff.rfl, List.lookup_isSome_iff]
      constructor
      · rintro ⟨entry, mem, h⟩
        exact ⟨entry, mem, (beq_iff_eq.mp h).symm⟩
      · rintro ⟨entry, mem, h⟩
        exact ⟨entry, mem, beq_iff_eq.mpr h.symm⟩
    _ ↔ key ∈ snapshot.symbols.toList := by rw [← List.mem_map, List.zipIdx_map_fst]

private theorem alphabet (symbols : snapshot.symbols.toList.Nodup)
    (present : snapshot.symbols.toList.all (fun key => match key with
      | .terminal look => knownInput grammar look | .nonterminal _ => true) = true)
    (complete : (.eof :: grammar.terminals.map Lookahead.token).all
      (fun look => snapshot.symbols.toList.contains (.terminal look)) = true) :
    (fun look => snapshot.tables.codes.contains (.terminal look)) = knownInput grammar := by
  funext look
  apply Bool.eq_iff_iff.mpr
  rw [code_mem symbols]
  constructor
  · exact List.all_eq_true.mp present (.terminal look)
  · intro known
    have member : look ∈ (.eof :: grammar.terminals.map Lookahead.token) := by
      cases look <;> simp_all [knownInput]
    simpa using List.all_eq_true.mp complete look member

private theorem row_checks
    (limit : data.limit ≤ 2 * snapshot.logicalStateCount + 2)
    (checked : ∀ state < snapshot.logicalStateCount, snapshot.checkReplayRow data state = true)
    (state : Nat) :
    snapshot.rowView state = data.state state ∧
      ∀ row, snapshot.rowAt state = some row → (row.cells.map Prod.fst).Nodup := by
  by_cases bound : state < snapshot.logicalStateCount
  · have checks := Bool.and_eq_true_iff.mp (checked state bound)
    refine ⟨of_decide_eq_true checks.1, ?_⟩
    intro row found
    exact of_decide_eq_true (by simpa only [found, Option.map_some, Option.getD_some] using checks.2)
  · have outside : ¬controlIndex (.lookup (.state state)) < data.limit := by
      simp only [controlIndex]
      omega
    simp [Snapshot.rowView, Snapshot.rowAt, bound, Input.state, outside]

public theorem queries_eq
    (metadata : snapshot.checkReplayMetadata grammar data = true)
    (indices : snapshot.checkReplayIndices grammar = true)
    (checked : ∀ state < snapshot.logicalStateCount, snapshot.checkReplayRow data state = true) :
    (snapshot.tables.forPush grammar).queries = data.queries grammar := by
  simp only [Snapshot.checkReplayMetadata, Bool.and_eq_true, decide_eq_true_eq] at metadata
  obtain ⟨⟨⟨limit, fallback, wildcard⟩, present⟩, complete⟩ := metadata
  obtain ⟨symbols, rows, rules⟩ := of_decide_eq_true indices
  have atState := row_checks limit checked
  have known := alphabet symbols present complete
  have defaultAt : (fun id => snapshot.tables.rows[id]?.join.map
      Silmaril.Formats.Lemon.Table.Runtime.Row.default) =
      (fun id => (data.state id).map StateRow.default) := by
    funext id
    rw [row_default snapshot rows, (atState id).1]
  have direct : (fun id look => snapshot.tables.direct id (.terminal look)) =
      (fun id look => (data.state id).bind (fun row => row.direct.lookup look)) := by
    funext id look
    rw [terminal_direct snapshot rows symbols id look (atState id).2, (atState id).1]
  have terminal : snapshot.tables.terminal = (data.queries grammar).terminal := by
    change terminalLookup _ _ _ _ _ = terminalLookup (knownInput grammar) _ _ _ _
    rw [known, defaultAt, direct]
    have fb : snapshot.tables.fallback = grammar.fallback := fallback
    have wc : snapshot.tables.wildcard = grammar.wildcard := wildcard
    rw [fb, wc]
  have nonterminal : snapshot.tables.goto = (data.queries grammar).gotoAction := by
    funext id lhs
    rw [goto_direct snapshot rows symbols id lhs (atState id).2, (atState id).1]
    rfl
  have retained : (fun id => snapshot.tables.rows[id]?.join.isSome) =
      (data.queries grammar).retained := by
    funext id
    rw [row_present snapshot rows, (atState id).1]
    rfl
  have rule : (fun id => (snapshot.tables.forPush grammar).productions[id]?) =
      (data.queries grammar).production := funext (productions_eq snapshot grammar rules)
  change PushQueries.mk (fun look => snapshot.tables.codes.contains (.terminal look))
    snapshot.tables.terminal (fun id => (snapshot.tables.forPush grammar).productions[id]?)
    snapshot.tables.goto (fun id => snapshot.tables.rows[id]?.join.isSome) = _
  have queryKnown : (data.queries grammar).known = knownInput grammar := rfl
  rw [terminal, nonterminal, retained, rule, known, ← queryKnown]

public theorem check_rows_of_blocks {count : Nat} (covered : snapshot.logicalStateCount ≤ 64 * count)
    (blocks : snapshot.checkReplayBlocks data count = true) (state : Nat)
    (inside : state < snapshot.logicalStateCount) : snapshot.checkReplayRow data state = true := by
  have lt := Nat.lt_of_lt_of_le inside covered
  clear inside covered
  induction count with
  | zero => omega
  | succ count ih =>
    have parts := Bool.and_eq_true_iff.mp blocks
    by_cases earlier : state < 64 * count
    · exact ih parts.1 earlier
    · apply List.all_eq_true.mp parts.2 state
      exact List.mem_range'.mpr ⟨state - 64 * count, by omega, by omega⟩

end Silmaril.Proofs.Formats.Lemon.Table.Runtime.Emitted.Replay
