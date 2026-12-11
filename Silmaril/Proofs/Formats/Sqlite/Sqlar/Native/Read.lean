module

public import Silmaril.Formats.Sqlite.Sqlar.Native.Image
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Formats.Sqlite.Integrity.Ownership.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Sqlar.Native

open Silmaril.Formats (Bytes)
open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Sqlar
open Silmaril.Formats.Sqlite.Sqlar.Native
open Silmaril.Formats.Sqlite.Integrity.Ownership (Frame Claims)

theorem row_columns {slots : Slots} {r : Row} (h : row? slots = some r) :
    columns r = slots := by
  unfold row? at h
  split at h
  · rename_i n m t sz d
    by_cases hm : 0 ≤ m.toInt
    · have he : Int64.ofInt m.toNatClampNeg = m := by
        change Int64.ofInt (m.toInt.toNat : Int) = m
        rw [Int.toNat_of_nonneg hm, Int64.ofInt_toInt]
      cases d <;> simp [hm] at h <;> subst r <;>
        simp [columns, he]
    · simp [hm] at h
  · cases h

theorem member_columns {slots : Slots} {fuel : Nat} {m : Member}
    (h : member? slots fuel = some m) : columns m.row = slots := by
  simp [member?, Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, _, c, _, hc⟩ := h
  have ok : admit r c = .ok m := by cases e : admit r c <;> simp_all [Except.toOption]
  rw [(admit_preserves ok).1]
  exact row_columns hr

theorem members_columns {slots : List Slots} {fuel : Nat} {a : Archive}
    (h : members? slots fuel = some a) : projection a = slots := by
  induction slots generalizing fuel a with
  | nil => cases h; rfl
  | cons row rows ih =>
    simp [members?, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, ms, hms, rfl⟩ := h
    exact congrArg₂ List.cons (member_columns hm) (ih hms)

theorem project_sound {rows : List Slots} {a : Archive} (h : project? rows = some a) :
    Tree a ∧ (projection a).Perm rows := by
  simp [project?, Option.bind_eq_some_iff] at h
  obtain ⟨_, ms, hms, tree, rfl⟩ := h
  refine ⟨tree, ?_⟩
  rw [← members_columns hms]
  exact (List.mergeSort_perm ms byName).map _

theorem drain_sound {fuel : Nat} {c : BTree.Rowid.Cursor} {b : Batch}
    (h : drain? fuel c = some b) : Drained c b.rows b.pages ∧ b.rows.length < fuel := by
  induction fuel generalizing c b with
  | zero => cases h
  | succ n ih =>
    unfold drain? at h
    split at h
    · cases h
    · cases h
      exact ⟨.eof _ (by assumption), by simp⟩
    · simp [Option.bind_eq_some_iff] at h
      obtain ⟨v, hv, rest, hr, rfl⟩ := h
      obtain ⟨tail, bound⟩ := ih hr
      exact ⟨.step (by assumption) hv tail, Nat.succ_lt_succ bound⟩

theorem drain_complete {c : BTree.Rowid.Cursor} {rows : List Slots} {pages : List Nat}
    (h : Drained c rows pages) {fuel : Nat} (hf : rows.length < fuel) :
    drain? fuel c = some ⟨rows, pages⟩ := by
  induction h generalizing fuel with
  | eof c he =>
    cases fuel <;> simp_all [drain?]
  | step hn hv _ ih =>
    cases fuel with
    | zero => simp at hf
    | succ n => simp [drain?, hn, hv, ih (fuel := n) (by simpa using hf)]

theorem separated_page {f : Frame} {cs : Claims} (h : separated f cs)
    {page : Nat} (hp : page ∈ cs.pages) :
    f.InBounds page ∧ ¬ f.Reserved page ∧ cs.pages.count page = 1 := by
  have ok := List.all_eq_true.mp h
  have hi : .invalidPage page ∉ Integrity.Ownership.scan f cs := fun hx => by
    simpa [unseen] using ok _ hx
  have hd : .secondReference page ∉ Integrity.Ownership.scan f cs := fun hx => by
    simpa [unseen] using ok _ hx
  have hr : .pointerMapReferenced page ∉ Integrity.Ownership.scan f cs := fun hx => by
    simpa [unseen] using ok _ hx
  rw [Integrity.Ownership.mem_scan_invalidPage] at hi
  rw [Integrity.Ownership.mem_scan_secondReference] at hd
  rw [Integrity.Ownership.mem_scan_pointerMapReferenced] at hr
  have pos := List.count_pos_iff.mpr hp
  unfold Frame.InBounds at *
  unfold Frame.Reserved
  grind

theorem scanRows_iff (maxRows : Nat) (image : File.Image) (root : Nat) (b : Batch) :
    scanRows? maxRows image root = some b ↔ ScannedRows maxRows image root b := by
  constructor
  · intro h
    simp [scanRows?, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, hb⟩ := h
    have ok : BTree.Rowid.openCursor image root limits = .ok c := by
      cases e : BTree.Rowid.openCursor image root limits <;> simp_all [Except.toOption]
    obtain ⟨hd, size⟩ := drain_sound hb
    exact ⟨c, ok, hd, by omega⟩
  · rintro ⟨c, hc, hd, size⟩
    have he := drain_complete hd (fuel := maxRows + 1) (by omega)
    simpa [scanRows?, hc, Except.toOption] using he

theorem scan_iff (image : File.Image) (root : Nat) (b : Batch) :
    scan? image root = some b ↔ Scanned image root b :=
  scanRows_iff 1024 image root b

theorem readWithCatalogLimit_of_source {maxObjects : Nat} {bytes : Bytes} {rows : List Slots}
    (h : SourceWithCatalogLimit maxObjects bytes rows) :
    readWithCatalogLimit? maxObjects bytes = project? rows := by
  obtain ⟨i, s, cat, d, f, hi, sup, hs, hc, hd, hf, h1, ht, sep, rfl⟩ := h
  simp [readWithCatalogLimit?, hi, sup, (scanRows_iff ..).mpr hs, hc,
    (scan_iff ..).mpr hd, hf, h1, ht, sep]

theorem readWithCatalogLimit_iff (maxObjects : Nat) (bytes : Bytes) (a : Archive) :
    readWithCatalogLimit? maxObjects bytes = some a ↔
      ∃ rows, SourceWithCatalogLimit maxObjects bytes rows ∧ project? rows = some a := by
  constructor
  · intro h
    simp [readWithCatalogLimit?, Option.bind_eq_some_iff, scanRows_iff, scan_iff] at h
    obtain ⟨i, hi, sup, s, hs, cat, hc, d, hd, f, hf, ⟨h1, ht⟩, sep, proj⟩ := h
    exact ⟨d.rows, ⟨i, s, cat, d, f, hi, sup, hs, hc, hd, hf, h1, ht, sep, rfl⟩, proj⟩
  · rintro ⟨rows, hr, ha⟩
    exact (readWithCatalogLimit_of_source hr).trans ha

theorem readWithCatalogLimit_mono {lo hi : Nat} {bytes : Bytes} {a : Archive}
    (le : lo ≤ hi) (h : readWithCatalogLimit? lo bytes = some a) :
    readWithCatalogLimit? hi bytes = some a := by
  obtain ⟨rows, src, proj⟩ := (readWithCatalogLimit_iff ..).mp h
  obtain ⟨i, s, cat, d, f, parsed, sup, ⟨c, opened, drained, size⟩, rest⟩ := src
  exact (readWithCatalogLimit_iff ..).mpr
    ⟨rows, ⟨i, s, cat, d, f, parsed, sup, ⟨c, opened, drained, size.trans le⟩, rest⟩, proj⟩

theorem catalog_selected {rows : List Slots} {cat : Catalog} (h : catalog? rows = some cat) :
    ∃ objects, rows.mapM object? = some objects ∧
      cat.table ∈ objects ∧ cat.table.type = "table" ∧ cat.table.name = "sqlar" ∧
      schemaOK cat.table.sql ∧ cat.index ∈ objects ∧
      cat.index.name = "sqlite_autoindex_sqlar_1" ∧ cat.index.tableName = "sqlar" := by
  simp [catalog?, Option.bind_eq_some_iff] at h
  obtain ⟨objects, ho, _, _, table, ht, index, hi, rfl⟩ := h
  have tm := List.mem_of_find?_eq_some ht
  have im := List.mem_of_find?_eq_some hi
  have tp := List.find?_some ht
  have ip := List.find?_some hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at tp ip
  exact ⟨objects, ho, tm, tp.2.1.1, tp.2.1.2, tp.2.2, im, ip.2.1.2, ip.2.1.1.2⟩

theorem project_sorted {rows : List Slots} {a : Archive} (h : project? rows = some a) :
    a.Pairwise (fun m n => byName m n = true) := by
  simp [project?, Option.bind_eq_some_iff] at h
  obtain ⟨_, ms, _, _, rfl⟩ := h
  apply List.pairwise_mergeSort
  · intro x y z hxy hyz
    simp only [byName, decide_eq_true_eq] at *
    exact Std.le_trans hxy hyz
  · intro x y
    simpa [byName] using (Std.le_total : x.name ≤ y.name ∨ y.name ≤ x.name)

theorem content_complete (m : Member) (hc : usePacked m → storedSize m ≤ 16384) :
    content? m.row = some m.content := by
  have h := m.valid.2.2.2
  cases e : m.content with
  | directory =>
    simp only [e, represents] at h
    simp [content?, h.2.2]
  | link target =>
    simp only [e, represents] at h
    simp [content?, h.2.2.1]
  | file bytes =>
    simp only [e, represents] at h
    cases hd : m.row.data <;> simp only [hd, and_false] at h
    obtain ⟨_, size, raw | ⟨lt, ok⟩⟩ := h
    · simp [content?, hd, size, raw]
    · simp only [usePacked, storedSize, hd, size, Int.toNat_natCast, decide_eq_true_eq] at hc
      simp [content?, hd, size, lt, hc lt, ok]
      omega

theorem member_complete {slots : Slots} {m : Member} {remaining : Nat}
    (hr : row? slots = some m.row) (hs : m.row.sz.toNat ≤ remaining)
    (hc : usePacked m → storedSize m ≤ 16384) : member? slots remaining = some m := by
  have hle : m.row.sz ≤ (remaining : Int) := by omega
  simp [member?, hr, hle, content_complete m hc, admit, m.valid, Except.toOption]

theorem row_inverse (m : Member) (bound : m.row.sz.toNat ≤ 16777216) :
    row? (columns m.row) = some m.row := by
  have h := m.valid.2.2.2
  have small : m.row.mode < 65536 ∧ -1 ≤ m.row.sz := by
    cases he : m.content <;> simp only [he, represents] at h <;> omega
  have mode := Int64.toInt_ofInt_of_le (n := m.row.mode) (by omega) (by omega)
  have mtime := Int64.toInt_ofInt_of_le (n := m.row.mtime) m.valid.2.1 m.valid.2.2.1
  have size := Int64.toInt_ofInt_of_le (n := m.row.sz) (by omega) (by omega)
  simp only [columns, row?, mode, mtime, size, Int.toNat_natCast]
  cases hd : m.row.data <;> simp [← hd]

end Silmaril.Proofs.Formats.Sqlite.Sqlar.Native
