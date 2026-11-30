module
public import Silmaril.Formats.Lemon.Table.Runtime.Emitted.Replay.Defs
import Std.Data.HashMap.Lemmas
import Init.Data.List.Monadic

namespace Silmaril.Proofs.Formats.Lemon.Table.Runtime.Emitted.Replay

open Silmaril.Formats.Lemon.Table
open Silmaril.Formats.Lemon.Table.Runtime
open Silmaril.Formats.Lemon.Table.Runtime.Emitted

public theorem lookup_of_mem_iff {K V : Type} [BEq K] [LawfulBEq K]
    {items : List (K × V)} {key : K} {value : Option V}
    (entries : ∀ v, (key, v) ∈ items ↔ value = some v) :
    items.lookup key = value := by
  cases hit : items.lookup key with
  | some v =>
    obtain ⟨_, _, split, _⟩ := List.lookup_eq_some_iff.mp hit
    exact ((entries v).mp (by simp [split])).symm
  | none =>
    cases value with
    | none => rfl
    | some v =>
      have bad := List.lookup_eq_none_iff.mp hit (key, v) ((entries v).mpr rfl)
      simp at bad

public theorem lookup_mem {K V : Type} [BEq K] [LawfulBEq K] {items : List (K × V)}
    {key : K} {value : V} (found : items.lookup key = some value) : (key, value) ∈ items := by
  obtain ⟨_, _, split, _⟩ := List.lookup_eq_some_iff.mp found
  simp [split]

public theorem lookup_of_mem {K V : Type} [BEq K] [LawfulBEq K] {items : List (K × V)}
    {key : K} {value : V} (unique : (items.map Prod.fst).Nodup) (mem : (key, value) ∈ items) :
    items.lookup key = some value := by
  induction items with
  | nil => simp at mem
  | cons head tail ih =>
    obtain ⟨k, v⟩ := head
    have ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with h | h
    · cases h
      simp
    · have different : key ≠ k := by
        intro eq
        exact fresh (List.mem_map.mpr ⟨(key, value), h, eq⟩)
      simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr different] using ih rest h

private theorem lookup_map_values {K V W : Type} [BEq K] (items : List (K × V))
    (f : V → W) (key : K) :
    (items.map fun kv => (kv.1, f kv.2)).lookup key = (items.lookup key).map f := by
  induction items with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp_all

private def fill {V : Type} (entries : List (Nat × V)) (initial : Array (Option V)) :
    Array (Option V) :=
  entries.foldl (fun array entry => array.setIfInBounds entry.1 (some entry.2)) initial

private theorem size_fill {V : Type} (entries : List (Nat × V)) (initial : Array (Option V)) :
    (fill entries initial).size = initial.size := by
  induction entries generalizing initial with
  | nil => rfl
  | cons entry rest ih =>
    change (fill rest (initial.setIfInBounds entry.1 (some entry.2))).size = initial.size
    rw [ih]
    simp

private theorem of_fill {V : Type} (entries : List (Nat × V)) (initial : Array (Option V))
    (index : Nat) (inside : index < initial.size) (unique : (entries.map Prod.fst).Nodup) :
    (fill entries initial)[index]? = ((entries.lookup index).map some).or (initial[index]?) := by
  induction entries generalizing initial with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨key, value⟩ := head
    have ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    have step : fill ((key, value) :: rest) initial =
        fill rest (initial.setIfInBounds key (some value)) := rfl
    rw [step, ih _ (by simpa using inside) tail, List.lookup_cons]
    by_cases eq : index = key
    · subst key
      have absent : rest.lookup index = none := by
        apply List.lookup_eq_none_iff.mpr
        intro entry mem
        have ne : index ≠ entry.1 := fun h => fresh (List.mem_map.mpr ⟨entry, mem, h.symm⟩)
        simpa using ne
      simp [absent, Array.getElem?_setIfInBounds_self_of_lt inside]
    · simp [beq_eq_false_iff_ne.mpr eq, Array.getElem?_setIfInBounds_ne (Ne.symm eq)]

private theorem fill_replicate {V : Type} (entries : List (Nat × V)) (count index : Nat)
    (unique : (entries.map Prod.fst).Nodup) :
    ((fill entries (Array.replicate count none))[index]?).join =
      if index < count then entries.lookup index else none := by
  by_cases inside : index < count
  · rw [of_fill entries _ index (by simpa using inside) unique]
    simp only [Array.getElem?_replicate, inside, ↓reduceIte]
    cases entries.lookup index <;> rfl
  · rw [Array.getElem?_eq_none_iff.mpr (by simpa [size_fill] using Nat.le_of_not_gt inside)]
    simp [inside]

private def denseRow (snapshot : Snapshot) (row : SparseRow) :
    Silmaril.Formats.Lemon.Table.Runtime.Row :=
  ⟨fill row.cells (Array.replicate snapshot.symbols.size none), row.default⟩

private theorem tables_rows (snapshot : Snapshot) :
    snapshot.tables.rows =
      fill (snapshot.sparseRows.map fun (index, row) => (index, denseRow snapshot row))
        (Array.replicate snapshot.logicalStateCount none) := by
  unfold Snapshot.sparseRows fill
  simp only [List.foldl_map]
  simp [Snapshot.tables, denseRow, fill, List.forIn_pure_yield_eq_foldl]

private theorem tableRow (snapshot : Snapshot) (unique : (snapshot.sparseRows.map Prod.fst).Nodup)
    (index : Nat) :
    snapshot.tables.rows[index]?.join = (snapshot.rowAt index).map (denseRow snapshot) := by
  rw [tables_rows, fill_replicate]
  · by_cases inRange : index < snapshot.logicalStateCount
    · simp [inRange, Snapshot.rowAt, lookup_map_values]
    · simp [inRange, Snapshot.rowAt]
  · simpa [List.map_map, Function.comp_def] using unique

private theorem denseCell (snapshot : Snapshot) (row : SparseRow)
    (unique : (row.cells.map Prod.fst).Nodup) {index : Nat} (inRange : index < snapshot.symbols.size) :
    (denseRow snapshot row).direct[index]?.join = row.cells.lookup index := by
  simpa [denseRow, inRange] using fill_replicate row.cells snapshot.symbols.size index unique

public theorem hash_lookup {K V : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (entries : List (K × V)) (unique : (entries.map Prod.fst).Nodup) (key : K) :
    (({} : Std.HashMap K V).insertMany entries)[key]? = entries.lookup key := by
  cases hit : entries.lookup key with
  | none =>
    apply (Std.HashMap.getElem?_insertMany_list_of_contains_eq_false ?_).trans
      Std.HashMap.getElem?_empty
    apply Bool.eq_false_iff.mpr
    intro yes
    have mem : key ∈ entries.map Prod.fst := by simpa using yes
    obtain ⟨⟨other, v⟩, bound, rfl⟩ := List.mem_map.mp mem
    rw [lookup_of_mem unique bound] at hit
    contradiction
  | some value =>
    apply Std.HashMap.getElem?_insertMany_list_of_mem (by simp) _ (lookup_mem hit)
    simpa [List.Nodup, List.pairwise_map, beq_eq_false_iff_ne] using unique

public theorem symbol_codes (snapshot : Snapshot) (unique : snapshot.symbols.toList.Nodup)
    (key : Key) : snapshot.tables.codes[key]? = snapshot.symbols.toList.zipIdx.lookup key := by
  change (({} : Std.HashMap Key Nat).insertMany snapshot.symbols.toList.zipIdx)[key]? = _
  exact hash_lookup _ (by simpa [List.zipIdx_map_fst] using unique) key

private theorem namedCell (snapshot : Snapshot) (row : SparseRow)
    (symbols : snapshot.symbols.toList.Nodup) (cells : (row.cells.map Prod.fst).Nodup)
    (key : Key) :
    (snapshot.namedCells row).lookup key =
      (snapshot.symbols.toList.zipIdx.lookup key).bind (fun index => row.cells.lookup index) := by
  apply lookup_of_mem_iff
  intro action
  simp only [Snapshot.namedCells, List.mem_filterMap, Option.bind_eq_some_iff]
  have distinct : (snapshot.symbols.toList.zipIdx.map Prod.fst).Nodup := by
    simpa [List.zipIdx_map_fst] using symbols
  constructor
  · rintro ⟨⟨index, raw⟩, hit, lookup⟩
    obtain ⟨label, named, eq⟩ := Option.map_eq_some_iff.mp lookup
    cases eq
    have sym := List.mk_mem_zipIdx_iff_getElem?.mpr (Array.getElem?_toList.trans named)
    exact ⟨index, lookup_of_mem distinct sym, lookup_of_mem cells hit⟩
  · rintro ⟨index, named, hit⟩
    have sym := List.mk_mem_zipIdx_iff_getElem?.mp (lookup_mem named)
    exact ⟨(index, action), lookup_mem hit,
      Option.map_eq_some_iff.mpr ⟨key, Array.getElem?_toList.symm.trans sym, rfl⟩⟩

public theorem row_default (snapshot : Snapshot) (unique : (snapshot.sparseRows.map Prod.fst).Nodup)
    (index : Nat) :
    snapshot.tables.rows[index]?.join.map Silmaril.Formats.Lemon.Table.Runtime.Row.default =
      (snapshot.rowView index).map Silmaril.Formats.Lemon.Semantics.Replay.StateRow.default := by
  rw [tableRow snapshot unique]
  unfold Snapshot.rowView
  cases snapshot.rowAt index <;> rfl

public theorem row_present (snapshot : Snapshot) (unique : (snapshot.sparseRows.map Prod.fst).Nodup)
    (index : Nat) : snapshot.tables.rows[index]?.join.isSome = (snapshot.rowView index).isSome := by
  rw [tableRow snapshot unique]
  unfold Snapshot.rowView
  cases snapshot.rowAt index <;> rfl

private theorem direct_named (snapshot : Snapshot) (rows : (snapshot.sparseRows.map Prod.fst).Nodup)
    (symbols : snapshot.symbols.toList.Nodup) (index : Nat) (key : Key)
    (cells : ∀ row, snapshot.rowAt index = some row → (row.cells.map Prod.fst).Nodup) :
    snapshot.tables.direct index key =
      (snapshot.rowAt index).bind (fun row => (snapshot.namedCells row).lookup key) := by
  unfold Tables.direct
  rw [tableRow snapshot rows]
  cases found : snapshot.rowAt index with
  | none => rfl
  | some row =>
    simp only [Option.map_some, Option.bind_some]
    rw [namedCell snapshot row symbols (cells _ found), symbol_codes snapshot symbols]
    cases hit : snapshot.symbols.toList.zipIdx.lookup key with
    | none => rfl
    | some code =>
      have bound := (List.mem_zipIdx' (lookup_mem hit)).1
      exact denseCell snapshot row (cells _ found) (by simpa using bound)

private theorem project_cells {K : Type} [BEq K] [LawfulBEq K] (name : Key → Option K)
    (key : Key) (label : K) (recognizes : ∀ k, name k = some label ↔ k = key)
    (entries : List (Key × Decision)) :
    (cellsBy name entries).lookup label = entries.lookup key := by
  induction entries with
  | nil => rfl
  | cons cell rest ih =>
    obtain ⟨k, action⟩ := cell
    cases named : name k with
    | none =>
      have ne : key ≠ k := by
        intro eq
        have hit := (recognizes k).2 eq.symm
        rw [named] at hit
        cases hit
      simpa [cellsBy, List.lookup_cons, named, beq_eq_false_iff_ne.mpr ne] using ih
    | some visible =>
      by_cases same : label = visible
      · subst label
        have eq := (recognizes k).1 named
        subst k
        simp [cellsBy, named]
      · have ne : key ≠ k := by
          intro eq
          exact same (Option.some.inj (((recognizes k).2 eq.symm).symm.trans named))
        simpa [cellsBy, List.lookup_cons, named, beq_eq_false_iff_ne.mpr ne,
          beq_eq_false_iff_ne.mpr same] using ih

public theorem terminal_direct (snapshot : Snapshot)
    (rows : (snapshot.sparseRows.map Prod.fst).Nodup) (symbols : snapshot.symbols.toList.Nodup)
    (index : Nat) (look : Lookahead)
    (cells : ∀ row, snapshot.rowAt index = some row → (row.cells.map Prod.fst).Nodup) :
    snapshot.tables.direct index (.terminal look) =
      (snapshot.rowView index).bind (fun row => row.direct.lookup look) := by
  rw [direct_named snapshot rows symbols index _ cells]
  unfold Snapshot.rowView
  cases snapshot.rowAt index with
  | none => rfl
  | some row =>
    simp only [Option.map_some, Option.bind_some, Snapshot.namedRow]
    symm
    apply project_cells
    intro key
    cases key <;> simp [terminalName]

public theorem goto_direct (snapshot : Snapshot)
    (rows : (snapshot.sparseRows.map Prod.fst).Nodup) (symbols : snapshot.symbols.toList.Nodup)
    (index : Nat) (lhs : String)
    (cells : ∀ row, snapshot.rowAt index = some row → (row.cells.map Prod.fst).Nodup) :
    snapshot.tables.goto index lhs = (snapshot.rowView index).bind (fun row => row.gotos.lookup lhs) := by
  rw [Tables.goto, direct_named snapshot rows symbols index _ cells]
  unfold Snapshot.rowView
  cases snapshot.rowAt index with
  | none => rfl
  | some row =>
    simp only [Option.map_some, Option.bind_some, Snapshot.namedRow]
    symm
    apply project_cells
    intro key
    cases key <;> simp [nonterminalName]

public theorem productions_eq (snapshot : Snapshot) (grammar : Grammar)
    (unique : (grammar.rules.toList.map Production.id).Nodup) (id : RuleId) :
    (snapshot.tables.forPush grammar).productions[id]? =
      Silmaril.Formats.Lemon.Semantics.Replay.production grammar id := by
  change (({} : Std.HashMap RuleId Production).insertMany
    (grammar.rules.toList.map fun rule => (rule.id, rule)))[id]? =
      Silmaril.Formats.Lemon.Semantics.Replay.production grammar id
  rw [hash_lookup _ (by simpa [List.map_map, Function.comp_def] using unique)]
  unfold Silmaril.Formats.Lemon.Semantics.Replay.production
  rw [← Array.find?_toList]
  generalize grammar.rules.toList = entries
  induction entries with
  | nil => rfl
  | cons prod rest ih =>
    by_cases eq : id = prod.id
    · simp [eq]
    · simp only [List.map_cons, List.lookup_cons, List.find?_cons, beq_eq_false_iff_ne.mpr eq,
        beq_eq_false_iff_ne.mpr (Ne.symm eq)]
      exact ih

end Silmaril.Proofs.Formats.Lemon.Table.Runtime.Emitted.Replay
