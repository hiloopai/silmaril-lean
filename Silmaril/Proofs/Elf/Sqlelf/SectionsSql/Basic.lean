module

public import Silmaril.Elf.Sqlelf.SectionsSql.Defs
public import Silmaril.Elf.Sqlelf.Sections.Thms
public import Silmaril.Semantics.SQLite.Relational.Executor.Catalog.Thms
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

public section

namespace Silmaril.Proofs.Elf.Sqlelf.SectionsSql

open Silmaril.SQLite.Relational
open Silmaril.Elf (Parses File Section parse)
open Silmaril.Elf.Sqlelf (SectionRow SectionsTable)
open Silmaril.Elf.Sqlelf.SectionsSql
open Silmaril.X86.Link (Blob)

/-! ## Integers -/

theorem sqlInt?_eq_some_iff {n : Nat} {x : Int64} : sqlInt? n = some x ↔ x.toInt = n := by
  unfold sqlInt?
  split
  · rename_i h
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact Int64.toInt_ofNat_of_lt h
    · intro hx; exact Int64.toInt_inj.mp (by rw [hx, Int64.toInt_ofNat_of_lt h])
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    intro hx
    have := x.toInt_lt
    omega

theorem sqlInt?_isSome_iff {n : Nat} : (sqlInt? n).isSome ↔ n < 2 ^ 63 := by
  unfold sqlInt?; split <;> simp <;> omega

/-! ## Rows -/

theorem encodeRow_ok_iff {i : Nat} {r : SectionRow} {v : Fin 6 → SqlValue} :
    encodeRow i r = .ok v ↔ Encodes r v := by
  simp only [Encodes, ← sqlInt?_eq_some_iff]
  unfold encodeRow
  cases sqlInt? r.offset <;> cases sqlInt? r.size <;> simp [eq_comm]

theorem encodeRow_isOk_iff {i : Nat} {r : SectionRow} :
    (∃ v, encodeRow i r = .ok v) ↔ r.offset < 2 ^ 63 ∧ r.size < 2 ^ 63 := by
  rw [← sqlInt?_isSome_iff, ← sqlInt?_isSome_iff]
  unfold encodeRow
  cases sqlInt? r.offset <;> cases sqlInt? r.size <;> simp

theorem text?_text (s : String) : text? (text s) = some s := by
  simp [text?, text, Text.utf8, String.fromUTF8?, s.isValidUTF8, String.fromUTF8]

theorem nat?_integer {x : Int64} {n : Nat} (h : x.toInt = n) : nat? (.integer x) = some n := by
  simp [nat?, h]

theorem encodes_decodeRow {r : SectionRow} {v : Fin 6 → SqlValue} (h : Encodes r v) :
    decodeRow v = some r := by
  obtain ⟨o, s, ho, hs, rfl⟩ := h
  simp [Silmaril.Elf.Sqlelf.SectionsSql.decodeRow, cells, text?_text, nat?_integer ho, nat?_integer hs, blob?]

theorem encodes_unique {r r' : SectionRow} {v : Fin 6 → SqlValue} (h : Encodes r v)
    (h' : Encodes r' v) : r = r' :=
  Option.some.inj ((encodes_decodeRow h).symm.trans (encodes_decodeRow h'))

/-! ## Tables -/

theorem tableRow_get (id : Int64) (v : Fin 6 → SqlValue) : (tableRow id v).get = v := rfl

theorem tableRow_rowId? (id : Int64) (v : Fin 6 → SqlValue) : (tableRow id v).rowId? = some id :=
  rfl

/-- The rowids that `encodeFrom i` assigns. -/
def rowIds (i n : Nat) : List (Option Int64) := (List.range' (i + 1) n).map fun j => some (Int64.ofNat j)

theorem encodeFrom_ok {i : Nat} :
    ∀ {rows : List SectionRow} {trs : List (TableRow ValueModel.sqlValue schema)},
      encodeFrom i rows = .ok trs →
      List.Forall₂ (fun row r => Encodes r row.get) trs rows ∧
        trs.map TableRow.rowId? = rowIds i rows.length
  | [], trs, h => by
    simp only [encodeFrom, Except.ok.injEq] at h
    subst h; exact ⟨.nil, rfl⟩
  | r :: rs, trs, h => by
    simp only [encodeFrom, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i v hv
      split at h
      · cases h
      · rename_i rest hrest
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨h₁, h₂⟩ := encodeFrom_ok (i := i + 1) hrest
        refine ⟨.cons (encodeRow_ok_iff.mp hv) h₁, ?_⟩
        simp only [List.map_cons, tableRow_rowId?, h₂, rowIds, List.length_cons, List.range'_succ]

theorem encodeFrom_isOk_iff {i : Nat} :
    ∀ {rows : List SectionRow},
      (∃ trs, encodeFrom i rows = .ok trs) ↔ ∀ r ∈ rows, r.offset < 2 ^ 63 ∧ r.size < 2 ^ 63
  | [] => by simp [encodeFrom]
  | r :: rs => by
    rw [List.forall_mem_cons, ← encodeRow_isOk_iff (i := i), ← encodeFrom_isOk_iff (i := i + 1)]
    simp only [encodeFrom, bind, Except.bind]
    constructor
    · rintro ⟨trs, h⟩
      split at h
      · cases h
      · rename_i v hv
        split at h
        · cases h
        · rename_i rest hrest
          exact ⟨⟨v, hv⟩, ⟨rest, hrest⟩⟩
    · rintro ⟨⟨v, hv⟩, ⟨rest, hrest⟩⟩
      exact ⟨_, by rw [hv]; simp only; rw [hrest]; rfl⟩

theorem rowIds_nodup {n : Nat} (h : n < 2 ^ 63) : (rowIds 0 n).Nodup := by
  refine List.Nodup.map_on ?_ (List.nodup_range' (s := 1) (n := n))
  intro x hx y hy hxy
  simp only [List.mem_range'_1] at hx hy
  have hx' := Int64.toInt_ofNat_of_lt (n := x) (by omega)
  have hy' := Int64.toInt_ofNat_of_lt (n := y) (by omega)
  simp only [Option.some.injEq] at hxy
  have := congrArg Int64.toInt hxy
  omega

theorem tableValid {sem : TableSemantics SqlValue Affinity Expr}
    {trs : List (TableRow ValueModel.sqlValue schema)} (h : (trs.map TableRow.rowId?).Nodup) :
    schema.TableValid ValueModel.sqlValue sem trs := by
  refine ⟨fun row _ => ⟨fun _ => rfl, rfl⟩, ?_⟩
  rw [List.Nodup, List.pairwise_map] at h
  refine h.imp fun {a b} hab => ?_
  simp [TableSchema.distinctRows, schema]
  exact .inr hab

theorem ofRows_ok_iff {sem : TableSemantics SqlValue Affinity Expr} {rows : List SectionRow}
    {t : Table sem} :
    ofRows sem rows = .ok t ↔ rows.length < 2 ^ 63 ∧ encodeFrom 0 rows = .ok t.rows := by
  unfold ofRows
  constructor
  · intro h
    split at h
    · rename_i hlen
      split at h
      · cases h
      · rename_i trs htrs
        split at h
        · rename_i t' ht'
          simp only [Except.ok.injEq] at h
          subst h
          unfold CheckedTable.check at ht'
          split at ht'
          · cases ht'; exact ⟨hlen, htrs⟩
          · cases ht'
        · cases h
    · cases h
  · rintro ⟨hlen, htrs⟩
    have hvalid := tableValid (sem := sem) (trs := t.rows) (by
      rw [(encodeFrom_ok htrs).2]; exact rowIds_nodup hlen)
    simp only [hlen, ite_true, htrs, CheckedTable.check, hvalid, dite_true]
    rfl

theorem ofRows_ok {sem : TableSemantics SqlValue Affinity Expr} {rows : List SectionRow}
    {t : Table sem} (h : ofRows sem rows = .ok t) :
    List.Forall₂ (fun row r => Encodes r row.get) t.rows rows ∧
      t.rows.map TableRow.rowId? = (List.range' 1 rows.length).map fun j => some (Int64.ofNat j) :=
  encodeFrom_ok (ofRows_ok_iff.mp h).2

theorem ofRows_isOk_iff {sem : TableSemantics SqlValue Affinity Expr} {rows : List SectionRow} :
    (∃ t, ofRows sem rows = .ok t) ↔
      rows.length < 2 ^ 63 ∧ ∀ r ∈ rows, r.offset < 2 ^ 63 ∧ r.size < 2 ^ 63 := by
  rw [← encodeFrom_isOk_iff (i := 0)]
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨hlen, htrs⟩ := ofRows_ok_iff.mp h
    exact ⟨hlen, _, htrs⟩
  · rintro ⟨hlen, trs, htrs⟩
    have hvalid := tableValid (sem := sem) (trs := trs) (by
      rw [(encodeFrom_ok htrs).2]; exact rowIds_nodup hlen)
    exact ⟨⟨trs, hvalid⟩, ofRows_ok_iff.mpr ⟨hlen, htrs⟩⟩

theorem ofRows_nil (sem : TableSemantics SqlValue Affinity Expr) :
    ∃ t, ofRows sem [] = .ok t ∧ t.rows = [] := by
  obtain ⟨t, h⟩ := ofRows_isOk_iff (sem := sem) (rows := []).mpr ⟨by decide, by simp⟩
  exact ⟨t, h, List.forall₂_nil_right_iff.mp (ofRows_ok h).1⟩

/-! ## From bytes -/

theorem ofBlob_invalid_iff (sem : TableSemantics SqlValue Affinity Expr) (path : String)
    (F : Blob) : ofBlob sem path F = .invalid ↔ parse F = none := by
  rw [← Silmaril.Elf.Sqlelf.Sections.ofBlob_invalid_iff path F]
  unfold ofBlob
  split
  · simp_all
  · simp_all
  · rename_i heq
    simp only [heq, reduceCtorEq, iff_false]
    split <;> simp

theorem ofBlob_unsupported_iff (sem : TableSemantics SqlValue Affinity Expr) (path : String)
    (F : Blob) : ofBlob sem path F = .unsupported ↔
      Silmaril.Elf.Sqlelf.Sections.ofBlob path F = .unsupported := by
  unfold ofBlob
  split
  · simp_all
  · simp_all
  · rename_i heq
    simp only [heq, reduceCtorEq, iff_false]
    split <;> simp

theorem ofBlob_table_iff {sem : TableSemantics SqlValue Affinity Expr} {path : String} {F : Blob}
    {t : Table sem} : ofBlob sem path F = .table t ↔
      ∃ st, Silmaril.Elf.Sqlelf.Sections.ofBlob path F = .rows st ∧ ofRows sem st.rows = .ok t := by
  unfold ofBlob
  split
  · simp_all
  · simp_all
  · rename_i st heq
    simp only [heq, Silmaril.Elf.Sqlelf.Sections.Outcome.rows.injEq, exists_eq_left']
    unfold ofTable
    split <;> simp_all

theorem ofBlob_overflow_iff {sem : TableSemantics SqlValue Affinity Expr} {path : String}
    {F : Blob} : (∃ e, ofBlob sem path F = .overflow e) ↔
      ∃ st, Silmaril.Elf.Sqlelf.Sections.ofBlob path F = .rows st ∧
        (2 ^ 63 ≤ st.rows.length ∨ ∃ r ∈ st.rows, 2 ^ 63 ≤ r.offset ∨ 2 ^ 63 ≤ r.size) := by
  unfold ofBlob
  split
  · simp_all
  · simp_all
  · rename_i st heq
    simp only [heq, Silmaril.Elf.Sqlelf.Sections.Outcome.rows.injEq, exists_eq_left']
    have key := ofRows_isOk_iff (sem := sem) (rows := st.rows)
    unfold ofTable
    split
    · rename_i e he
      simp only [Outcome.overflow.injEq, exists_eq', true_iff]
      by_contra hc
      push Not at hc
      obtain ⟨t, ht⟩ := key.mpr ⟨hc.1, fun r hr => hc.2 r hr⟩
      rw [he] at ht; cases ht
    · rename_i t ht
      simp only [reduceCtorEq, exists_false, false_iff]
      push Not
      obtain ⟨h₁, h₂⟩ := key.mp ⟨t, ht⟩
      exact ⟨h₁, h₂⟩

theorem snapshot?_eq_some_iff {sem : TableSemantics SqlValue Affinity Expr} {o : Outcome sem}
    {s : Snapshot ValueModel.sqlValue sem} : o.snapshot? = some s ↔ ∃ t, o = .table t ∧ s = snapshot t := by
  cases o <;> simp [Outcome.snapshot?, eq_comm]

theorem snapshot_tables {sem : TableSemantics SqlValue Affinity Expr} (t : Table sem) :
    (snapshot t).tables tableName = some ⟨schema, t⟩ := by
  simp [snapshot]

theorem snapshot_foreignKeysValid {sem : TableSemantics SqlValue Affinity Expr} (t : Table sem) :
    (snapshot t).ForeignKeysValid := by
  intro name s t' h
  simp only [snapshot] at h
  split at h
  · cases h; rfl
  · cases h

/-! ## The D3 point read -/

theorem execute_pointRead {sem : TableSemantics SqlValue Affinity Expr} (t : Table sem)
    (c : Fin 6) (k : Int64) :
    CatalogExecutor.execute sem (connection (snapshot t)) (pointRead (columnName c) k) =
      (.statement (.ok ⟨columnName c, CatalogExecutor.Target.lookup ⟨schema, c, t⟩ k⟩),
        connection (snapshot t)) := by
  fin_cases c <;> rfl

theorem encodes_functional {r : SectionRow} {v v' : Fin 6 → SqlValue} (h : Encodes r v)
    (h' : Encodes r v') : v = v' := by
  obtain ⟨o, s, ho, hs, rfl⟩ := h
  obtain ⟨o', s', ho', hs', rfl⟩ := h'
  rw [Int64.toInt_inj.mp (ho.trans ho'.symm), Int64.toInt_inj.mp (hs.trans hs'.symm)]

theorem ofRows_lookup_some {sem : TableSemantics SqlValue Affinity Expr} {rows : List SectionRow}
    {t : Table sem} (h : ofRows sem rows = .ok t) {j : Nat} (hj : j < rows.length)
    {v : Fin 6 → SqlValue} (hv : Encodes rows[j] v) (c : Fin 6) :
    CatalogExecutor.Target.lookup ⟨schema, c, t⟩ (Int64.ofNat (j + 1)) = some (v c) := by
  obtain ⟨h₁, h₂⟩ := ofRows_ok h
  have hlen : j < t.rows.length := h₁.length_eq ▸ hj
  rw [CatalogExecutor.Target.lookup_iff]
  refine ⟨t.rows[j], List.getElem_mem hlen, ?_, ?_⟩
  · have := congrArg (·[j]?) h₂
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlen,
      List.getElem?_eq_getElem (by simpa using hj : j < (List.range' 1 rows.length).length),
      Option.map_some, Option.some.injEq, List.getElem_range'] at this
    rw [this]; simp [Nat.add_comm]
  · have := (List.forall₂_iff_get.mp h₁).2 j hlen hj
    exact congrFun (encodes_functional this hv) c

theorem ofRows_lookup_none {sem : TableSemantics SqlValue Affinity Expr} {rows : List SectionRow}
    {t : Table sem} (h : ofRows sem rows = .ok t) {k : Int64}
    (hk : ∀ j < rows.length, k ≠ Int64.ofNat (j + 1)) (c : Fin 6) :
    CatalogExecutor.Target.lookup ⟨schema, c, t⟩ k = none := by
  rw [CatalogExecutor.Target.lookup_iff]
  intro row hrow hid
  have hmem : row.rowId? ∈ t.rows.map TableRow.rowId? := List.mem_map_of_mem hrow
  rw [(ofRows_ok h).2, hid] at hmem
  obtain ⟨m, hm, hmk⟩ := List.mem_map.mp hmem
  simp only [List.mem_range'_1, Option.some.injEq] at hm hmk
  exact hk (m - 1) (by omega) (by rw [← hmk]; congr 1; omega)

theorem forall₂_comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ}, List.Forall₂ R l₁ l₂ → List.Forall₂ S l₂ l₃ →
      List.Forall₂ (fun a c => ∃ b, R a b ∧ S b c) l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hr h₁, .cons hs h₂ => .cons ⟨_, hr, hs⟩ (forall₂_comp h₁ h₂)

theorem ofBlob_snapshot {sem : TableSemantics SqlValue Affinity Expr} {path : String} {F : Blob}
    {s : Snapshot ValueModel.sqlValue sem} (h : (ofBlob sem path F).snapshot? = some s) :
    ∃ A, Parses F A ∧ ∃ t : Table sem, s = snapshot t ∧
      List.Forall₂ (fun row sec => ∃ r, Silmaril.Elf.Sqlelf.Sections.row? path F.bytes sec = some r ∧
        Encodes r row.get) t.rows A.sections ∧
      t.rows.map TableRow.rowId? =
        (List.range' 1 A.sections.length).map fun j => some (Int64.ofNat j) := by
  obtain ⟨t, ht, rfl⟩ := snapshot?_eq_some_iff.mp h
  obtain ⟨st, hst, hrows⟩ := ofBlob_table_iff.mp ht
  obtain ⟨A, hA, hfile⟩ := Silmaril.Elf.Sqlelf.Sections.ofBlob_rows hst
  obtain ⟨-, hsec⟩ := Silmaril.Elf.Sqlelf.Sections.ofFile_rows hfile
  obtain ⟨h₁, h₂⟩ := ofRows_ok hrows
  refine ⟨A, hA, t, rfl, ?_, ?_⟩
  · exact (forall₂_comp h₁ hsec).imp fun _ _ ⟨r, he, hr⟩ => ⟨r, hr, he⟩
  · rw [h₂, hsec.length_eq]

theorem ofBlob_rows_nil {sem : TableSemantics SqlValue Affinity Expr} {path : String} {F : Blob}
    {st : SectionsTable String} (h : Silmaril.Elf.Sqlelf.Sections.ofBlob path F = .rows st)
    (hnil : st.rows = []) : ∃ t, ofBlob sem path F = .table t ∧ t.rows = [] := by
  obtain ⟨t, ht, hrows⟩ := ofRows_nil sem
  exact ⟨t, ofBlob_table_iff.mpr ⟨st, h, hnil ▸ ht⟩, hrows⟩

end Silmaril.Proofs.Elf.Sqlelf.SectionsSql
