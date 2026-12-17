module
public import Silmaril.Proofs.Formats.Sqlite.Integrity.Integrated.Traversal
public import Silmaril.Formats.Sqlite.Integrity.Tree.Thms
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Thms
public import Silmaril.Formats.Sqlite.Integrity.Decoder.Thms

/-! # The integrated check is exact for its specifications -/
public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Integrated

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Integrity (Header Object TableDef Interpretation Cell Profile
  SchemaCellSupported indexesOf tablesOf objectOf? decodeHeader?_of_headerAt Object.index?
  Object.table?)
open Silmaril.Formats.Sqlite.Integrity.Integrated
open Silmaril.Formats.Sqlite.Integrity.Tree (BTree TableTree TablePage walk?_eq_some_iff)

/-! ## The `Except` steps -/

theorem need_eq_ok {α β : Type} {gap : Gap} {o : Option α} {f : α → Except Gap β} {b : β} :
    need gap o f = .ok b ↔ ∃ a, o = some a ∧ f a = .ok b := by
  cases o <;> simp [need]

theorem ensure_eq_ok {β : Type} {gap : Gap} {c : Bool} {f : Unit → Except Gap β} {b : β} :
    ensure gap c f = .ok b ↔ c = true ∧ f () = .ok b := by
  unfold ensure; cases c <;> simp

theorem walkTables_eq_ok_iff (file : Bytes) (header : Header) (tables : List (Object × TableDef))
    (trees : List BTree) :
    walkTables file header tables = .ok trees ↔
      List.Forall₂ (fun table tree => TableTree file header table.1.row.rootPage tree)
        tables trees := by
  induction tables generalizing trees with
  | nil => cases trees <;> simp [walkTables]
  | cons table tables ih =>
    simp only [walkTables, need_eq_ok]
    constructor
    · rintro ⟨tree, htree, rest⟩
      split at rest
      next ts hw =>
        cases rest
        exact .cons ((walk?_eq_some_iff ..).mp htree) ((ih ts).mp hw)
      next => cases rest
    · intro h
      cases h with
      | cons head tail =>
        refine ⟨_, (walk?_eq_some_iff ..).mpr head, ?_⟩
        rw [(ih _).mpr tail]

/-! ## Extraction -/

theorem finish_eq_ok_iff (interp : Interpretation) (e e' : Extraction) :
    finish interp e = .ok e' ↔
      e' = e ∧
      (∀ tree ∈ e.trees, ∀ entry ∈ tree.nodes, NoInteriorFreeblock entry.2) ∧
      (∀ tree ∈ e.tables, ∀ cell ∈ tree.rows, cell.Decoded) ∧
      (∀ entry ∈ e.tableTrees interp, ∀ cell ∈ entry.2.rows, entry.1.2.RecordSupported cell) ∧
      (∀ entry ∈ e.tableTrees interp, ∀ cell ∈ entry.2.rows, entry.1.2.AffinitySupported cell) := by
  simp only [finish, ensure_eq_ok, decide_eq_true_eq, Except.ok.injEq, nodesOf_eq, rowsOf_eq]
  constructor
  · rintro ⟨a, b, c, d, rfl⟩; exact ⟨rfl, a, b, c, d⟩
  · rintro ⟨rfl, a, b, c, d⟩; exact ⟨a, b, c, d, rfl⟩

theorem extract?_eq_ok_iff (interp : Interpretation) (file : Bytes) (e : Extraction) :
    extract? interp file = .ok e ↔ Extracted interp file e := by
  simp only [extract?, need_eq_ok, ensure_eq_ok, decide_eq_true_eq, List.isEmpty_iff, rowsOf_eq]
  constructor
  · rintro ⟨h, hh, gates, f, hf, adm, fl, hfl, s, hs, dec, sup, idx, coh, rest⟩
    split at rest
    next => cases rest
    next ts hw =>
      obtain ⟨rfl, free, decs, recs, aff⟩ := (finish_eq_ok_iff ..).mp rest
      exact ⟨gates, hf, adm, hfl, (walk?_eq_some_iff _ _ _ _).mp hs, dec, sup, idx, coh,
        (walkTables_eq_ok_iff _ _ _ _).mp hw, free, decs, recs, aff⟩
  · intro h
    obtain ⟨header, frame, freelist, schema, tables⟩ := e
    refine ⟨header, decodeHeader?_of_headerAt h.schema.scope.headerAt, h.gates, frame, h.frame,
      h.frameAdmitted, freelist, h.freelist, schema, h.schema.walk?, h.schemaDecoded,
      h.schemaSupported, h.tablesOnly, h.coherent, ?_⟩
    have hw : walkTables file header (tablesOf (schemaObjects interp schema)) = .ok tables :=
      (walkTables_eq_ok_iff ..).mpr h.trees
    rw [hw]
    exact (finish_eq_ok_iff ..).mpr
      ⟨rfl, h.interiorFreeblocks, h.decoded, h.records, h.affinity⟩

theorem extracted_unique {interp : Interpretation} {file : Bytes} {a b : Extraction}
    (ha : Extracted interp file a) (hb : Extracted interp file b) : a = b :=
  Except.ok.inj (((extract?_eq_ok_iff ..).mpr ha).symm.trans ((extract?_eq_ok_iff ..).mpr hb))

theorem extract?_eq_error_iff (interp : Interpretation) (file : Bytes) :
    (∃ gap, extract? interp file = .error gap) ↔ ¬ Supported interp file := by
  unfold Supported
  constructor
  · rintro ⟨gap, hg⟩ ⟨e, he⟩
    rw [(extract?_eq_ok_iff ..).mpr he] at hg
    cases hg
  · intro h
    cases hx : extract? interp file with
    | error gap => exact ⟨gap, rfl⟩
    | ok e => exact (h ⟨e, (extract?_eq_ok_iff ..).mp hx⟩).elim

/-! ## The checks -/

theorem quickFailure?_eq_none_iff (interp : Interpretation) (e : Extraction) :
    quickFailure? interp e = none ↔ Checks interp e := by
  unfold quickFailure?
  constructor
  · intro h
    split at h
    · simp at h
    next hscan =>
      split at h
      · simp at h
      next hfind =>
        split at h
        · simp at h
        next names =>
          split at h
          · simp at h
          next agrees =>
            split at h
            · simp at h
            next notNull =>
              simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not, rowsOf_eq]
                at names agrees notNull
              refine ⟨(Integrity.Ownership.scan_eq_nil_iff ..).mp hscan, ?_, names, agrees, notNull⟩
              intro tree htree entry hentry
              rw [← nodesOf_eq] at hentry
              have := List.find?_eq_none.mp hfind entry (List.mem_flatMap.mpr ⟨tree, htree, hentry⟩)
              simpa using this
  · intro h
    rw [(Integrity.Ownership.scan_eq_nil_iff ..).mpr h.ownership]
    have hfind : (e.trees.flatMap nodesOf).find? (fun entry =>
        !decide (Covered e.header.usableSize entry.2)) = none := by
      apply List.find?_eq_none.mpr
      intro entry hentry
      obtain ⟨tree, htree, hentry⟩ := List.mem_flatMap.mp hentry
      rw [nodesOf_eq] at hentry
      simpa using h.coverage tree htree entry hentry
    have notNull := h.notNull
    simp only [← rowsOf_eq] at notNull
    simp only [hfind]
    rw [ite_eq_right (by simpa using h.names), ite_eq_right (by simpa using h.agrees),
      ite_eq_right (by simpa using notNull)]

theorem fullFailure?_eq_quickFailure? {interp : Interpretation} {e : Extraction}
    (h : indexesOf (e.objects interp) = []) : fullFailure? interp e = quickFailure? interp e := by
  unfold fullFailure?
  cases quickFailure? interp e <;> simp [h]

/-! ## Verdicts -/

theorem check_pass_iff (profile : Profile) (interp : Interpretation) (file : Bytes) :
    check profile interp file = .pass ↔ Spec profile interp file := by
  unfold check
  constructor
  · intro h
    cases hx : extract? interp file with
    | error gap => simp [hx] at h
    | ok e =>
      rw [hx] at h
      have he := (extract?_eq_ok_iff ..).mp hx
      cases hf : failure? profile interp e with
      | some f => simp [hf] at h
      | none =>
        cases profile with
        | quick => exact ⟨e, he, (quickFailure?_eq_none_iff ..).mp hf⟩
        | full =>
          have hq : quickFailure? interp e = none := by
            rw [← fullFailure?_eq_quickFailure? he.tablesOnly]; exact hf
          exact ⟨e, he, (quickFailure?_eq_none_iff ..).mp hq, he.tablesOnly⟩
  · intro h
    have ⟨e, he, hc⟩ : ∃ e, Extracted interp file e ∧ Checks interp e := by
      cases profile with
      | quick => exact h
      | full => obtain ⟨e, he, hc, -⟩ := h; exact ⟨e, he, hc⟩
    rw [(extract?_eq_ok_iff ..).mpr he]
    have hq := (quickFailure?_eq_none_iff ..).mpr hc
    cases profile with
    | quick => simp [failure?, hq]
    | full => simp [failure?, fullFailure?_eq_quickFailure? he.tablesOnly, hq]

theorem check_unsupported_iff (profile : Profile) (interp : Interpretation) (file : Bytes) :
    (∃ gap, check profile interp file = .unsupported gap) ↔ ¬ Supported interp file := by
  rw [← extract?_eq_error_iff]
  unfold check
  constructor
  · rintro ⟨gap, h⟩
    cases hx : extract? interp file with
    | error g => exact ⟨g, rfl⟩
    | ok e =>
      simp only [hx] at h
      cases hf : failure? profile interp e <;> simp [hf] at h
  · rintro ⟨gap, h⟩
    exact ⟨gap, by rw [h]⟩

theorem check_invalid_iff (profile : Profile) (interp : Interpretation) (file : Bytes) :
    (∃ failure, check profile interp file = .invalid failure) ↔
      Supported interp file ∧ ¬ Spec profile interp file := by
  rw [← check_pass_iff]
  have hu := check_unsupported_iff profile interp file
  cases hc : check profile interp file with
  | pass => simp
  | invalid f =>
    simp only [hc, reduceCtorEq, exists_false, false_iff, not_not] at hu
    simp [hu]
  | unsupported g => simp [hu.mp ⟨g, hc⟩]

theorem check_full_eq_quick (interp : Interpretation) (file : Bytes) :
    check .full interp file = check .quick interp file := by
  unfold check
  cases hx : extract? interp file with
  | error gap => rfl
  | ok e =>
    have he := (extract?_eq_ok_iff ..).mp hx
    simp only [failure?, fullFailure?_eq_quickFailure? he.tablesOnly]

theorem fullSpec_iff_quickSpec (interp : Interpretation) (file : Bytes) :
    FullSpec interp file ↔ QuickSpec interp file := by
  have full := check_pass_iff .full interp file
  have quick := check_pass_iff .quick interp file
  rw [check_full_eq_quick] at full
  exact full.symm.trans quick

theorem quickSpec_owned {interp : Interpretation} {file : Bytes} (h : QuickSpec interp file) :
    ∃ e, Extracted interp file e ∧ Integrity.Ownership.classify e.frame e.claims = .owned := by
  obtain ⟨e, he, hc⟩ := h
  exact ⟨e, he, (Integrity.Ownership.classify_owned_iff _ _).mpr
    ⟨he.frameAdmitted.admitted, he.frameAdmitted.autoVacuum, hc.ownership⟩⟩

/-! ## Consequences -/

theorem claims_pages (e : Extraction) :
    e.claims.pages = e.freelist.trunks ++ e.freelist.leaves ++ e.trees.flatMap BTree.pages := by
  simp only [Extraction.claims, Integrity.Ownership.Claims.pages,
    Integrity.Ownership.Claims.entries, Integrity.Ownership.FreelistClaim.ofFile]
  simp [List.map_flatMap, List.flatMap_map, treeClaim, Function.comp_def, treeClaim_pages]

theorem forall₂_zip {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) : ∀ p ∈ as.zip bs, R p.1 p.2 := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact head
    · exact ih p hp

theorem forall₂_map_left {α β γ : Type} {R : α → β → Prop} {f : β → γ} {g : α → γ}
    {as : List α} {bs : List β} (h : List.Forall₂ R as bs) (hfg : ∀ a b, R a b → f b = g a) :
    bs.map f = as.map g := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp [hfg _ _ head, ih]

theorem tablesOf_map_fst {objects : List Object} (h : indexesOf objects = []) :
    (tablesOf objects).map (·.1) = objects := by
  induction objects with
  | nil => rfl
  | cons object objects ih =>
    cases hd : object.definition with
    | table table =>
      have hi : indexesOf objects = [] := by
        simpa [indexesOf, Object.index?, hd] using h
      simp [tablesOf, Object.table?, hd] at ih ⊢
      exact ih hi
    | index index =>
      simp [indexesOf, Object.index?, hd] at h

theorem roots {interp : Interpretation} {file : Bytes} {e : Extraction}
    (h : Extracted interp file e) :
    e.claims.trees.map (·.root) = 1 :: (e.objects interp).map (·.row.rootPage) := by
  simp only [Extraction.claims, Extraction.trees, List.map_cons, List.map_map]
  congr 1
  · exact h.schema.root
  · rw [← tablesOf_map_fst h.tablesOnly, List.map_map]
    exact forall₂_map_left h.trees fun _ _ t => t.root

theorem rowids_lt {interp : Interpretation} {file : Bytes} {e : Extraction}
    (h : Extracted interp file e) :
    ∀ entry ∈ e.tableTrees interp,
      ((entry.2.rows.filterMap Cell.rowid).map Int64.toInt).Pairwise (· < ·) :=
  fun entry hentry => (forall₂_zip h.trees entry hentry).rowids_lt

end Silmaril.Proofs.Formats.Sqlite.Integrity.Integrated
