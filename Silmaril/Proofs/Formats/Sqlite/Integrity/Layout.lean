module
public import Silmaril.Formats.Sqlite.Integrity.Layout.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.Check

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity

private theorem same {α : Type} {x : Option α} {a b : α} (ha : x = some a) (hb : x = some b) :
    a = b := Option.some.inj (ha.symm.trans hb)

theorem headerAt_unique {file : Bytes} {a b : Header} (ha : HeaderAt file a)
    (hb : HeaderAt file b) : a = b := by
  cases a; cases b
  simp only [Header.mk.injEq]
  exact ⟨same ha.pageSizeField hb.pageSizeField, same ha.writeVersion hb.writeVersion,
    same ha.readVersion hb.readVersion, same ha.reserved hb.reserved,
    same ha.changeCounter hb.changeCounter, same ha.pageCount hb.pageCount,
    same ha.freelistTrunk hb.freelistTrunk, same ha.freelistCount hb.freelistCount,
    same ha.schemaFormat hb.schemaFormat, same ha.largestRoot hb.largestRoot,
    same ha.encoding hb.encoding, same ha.incrementalVacuum hb.incrementalVacuum,
    same ha.versionValidFor hb.versionValidFor⟩

private theorem toNat_typeByte (kind : LeafKind) : (UInt8.ofNat kind.typeByte).toNat = kind.typeByte := by
  cases kind <;> rfl
private theorem leaf_ne_interior (k j : LeafKind) : k.typeByte ≠ j.interiorTypeByte := by
  cases k <;> cases j <;> decide
private theorem typeByte_mem (k : LeafKind) : k.typeByte ∈ [2, 5, 10, 13] := by cases k <;> decide
private theorem interiorTypeByte_mem (k : LeafKind) : k.interiorTypeByte ∈ [2, 5, 10, 13] := by
  cases k <;> decide
private theorem interiorTypeByte_inj {a b : LeafKind} (h : a.interiorTypeByte = b.interiorTypeByte) :
    a = b := by
  cases a <;> cases b <;> first | rfl | (simp [LeafKind.interiorTypeByte] at h)

theorem leafAt_pageType {file : Bytes} {header : Header} {number : Nat} {page : File.View}
    {leaf : Leaf} (found : page ∈ pageView? file header number)
    (at_ : LeafAt page header.usableSize number leaf) :
    pageType? file header number = some leaf.kind.typeByte := by
  simp only [Option.mem_def] at found
  simp only [pageType?, found, Option.bind_some, at_.type, Option.map_some, toNat_typeByte]

private theorem typeByte_inj {a b : LeafKind} (h : a.typeByte = b.typeByte) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [LeafKind.typeByte] at h)

theorem leafAt_unique {page : File.View} {usableSize number : Nat} {a b : Leaf}
    (ha : LeafAt page usableSize number a) (hb : LeafAt page usableSize number b) : a = b := by
  have kind : a.kind = b.kind := by
    have := same ha.type hb.type
    apply typeByte_inj
    have h := congrArg UInt8.toNat this
    simpa only [toNat_typeByte] using h
  have length : a.cells.length = b.cells.length := same ha.cellCount hb.cellCount
  have cells : a.cells = b.cells := by
    apply List.ext_getElem length
    intro i hi hj
    have offset := same (ha.cells i hi).1 (hb.cells i hj).1
    rw [(ha.cells i hi).2, (hb.cells i hj).2, offset, kind]
  obtain ⟨kindA, freeA, startA, fragA, cellsA, tailA, unallocA⟩ := a
  obtain ⟨kindB, freeB, startB, fragB, cellsB, tailB, unallocB⟩ := b
  simp only at kind cells
  subst kind cells
  simp only [Leaf.mk.injEq, true_and]
  refine ⟨same ha.firstFreeblock hb.firstFreeblock, same ha.contentStart hb.contentStart,
    same ha.fragmented hb.fragmented, ha.reservedTail.trans hb.reservedTail.symm, ?_⟩
  exact ha.unallocated.trans hb.unallocated.symm

theorem pageAt_unique {file : Bytes} {header : Header} {number : Nat} {a b : Page}
    (ha : PageAt file header number a) (hb : PageAt file header number b) : a = b := by
  cases a with
  | leaf la =>
    obtain ⟨pa, foundA, atA⟩ := ha
    have typeA := leafAt_pageType foundA atA
    cases b with
    | leaf lb =>
      obtain ⟨pb, foundB, atB⟩ := hb
      simp only [Option.mem_def] at foundA foundB
      rw [foundA] at foundB
      cases foundB
      rw [leafAt_unique atA atB]
    | interior kind =>
      unfold PageAt at hb; rw [typeA] at hb
      exact absurd (Option.some.inj hb) (leaf_ne_interior _ _)
    | other byte =>
      unfold PageAt at hb; rw [typeA] at hb
      obtain ⟨eq, not⟩ := hb
      cases (Option.some.inj eq)
      exact absurd (typeByte_mem _) not
    | absent => unfold PageAt at hb; rw [typeA] at hb; cases hb
  | interior ka =>
    unfold PageAt at ha
    cases b with
    | leaf lb =>
      obtain ⟨pb, foundB, atB⟩ := hb
      rw [leafAt_pageType foundB atB] at ha
      exact absurd (Option.some.inj ha) (leaf_ne_interior _ _)
    | interior kb =>
      unfold PageAt at hb; rw [ha] at hb
      rw [interiorTypeByte_inj (Option.some.inj hb)]
    | other byte =>
      unfold PageAt at hb; rw [ha] at hb
      obtain ⟨eq, not⟩ := hb
      cases (Option.some.inj eq)
      exact absurd (interiorTypeByte_mem _) not
    | absent => unfold PageAt at hb; rw [ha] at hb; cases hb
  | other ba =>
    unfold PageAt at ha
    obtain ⟨eqA, notA⟩ := ha
    cases b with
    | leaf lb =>
      obtain ⟨pb, foundB, atB⟩ := hb
      rw [leafAt_pageType foundB atB] at eqA
      cases (Option.some.inj eqA)
      exact absurd (typeByte_mem _) notA
    | interior kb =>
      unfold PageAt at hb; rw [eqA] at hb
      cases (Option.some.inj hb)
      exact absurd (interiorTypeByte_mem _) notA
    | other bb =>
      unfold PageAt at hb
      rw [same eqA hb.1]
    | absent => unfold PageAt at hb; rw [eqA] at hb; cases hb
  | absent =>
    unfold PageAt at ha
    cases b with
    | leaf lb =>
      obtain ⟨pb, foundB, atB⟩ := hb
      rw [leafAt_pageType foundB atB] at ha; cases ha
    | interior kb => unfold PageAt at hb; rw [ha] at hb; cases hb
    | other bb => unfold PageAt at hb; rw [ha] at hb; cases hb.1
    | absent => rfl

private theorem mem_zipIdx_one {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    (l[i], i + 1) ∈ l.zipIdx 1 := by
  rw [List.mem_zipIdx_iff_le_and_getElem?_sub]
  simp [h]

theorem realizes_unique {file : Bytes} {a b : Database} (ha : Realizes file a)
    (hb : Realizes file b) : a = b := by
  have header := headerAt_unique ha.header hb.header
  have length : a.pages.length = b.pages.length := by
    rw [ha.pageCount, hb.pageCount, header]
  have pages : a.pages = b.pages := by
    apply List.ext_getElem length
    intro i hi hj
    have pa := ha.pages _ (mem_zipIdx_one a.pages i hi)
    have pb := hb.pages _ (mem_zipIdx_one b.pages i hj)
    rw [header] at pa
    exact pageAt_unique pa pb
  obtain ⟨headerA, lengthA, pagesA⟩ := a
  obtain ⟨headerB, lengthB, pagesB⟩ := b
  simp only at header pages
  subst header pages
  simp only [Database.mk.injEq, and_true, true_and]
  exact ha.fileLength.trans hb.fileLength.symm

theorem checkFile_checked {decode : Bytes → Option Database} {profile : Profile}
    {policy : Policy} {interp : Interpretation} {file : Bytes} {verdict : Verdict}
    (h : checkFile decode profile policy interp file = .checked verdict) :
    (∃ db, Realizes file db) ∧
      ∀ db, Realizes file db → check profile policy interp db = verdict := by
  unfold checkFile at h
  split at h
  next witness _ =>
    by_cases realized : Realizes file witness
    · simp only [realized, decide_true, ↓reduceIte, FileVerdict.checked.injEq] at h
      exact ⟨⟨witness, realized⟩, fun db realizes => by
        rw [realizes_unique realizes realized, h]⟩
    · simp [realized] at h
  next => cases h

end Silmaril.Proofs.Formats.Sqlite.Integrity
