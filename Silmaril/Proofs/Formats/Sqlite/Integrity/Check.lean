module
public import Silmaril.Formats.Sqlite.Integrity.Check.Defs
public import Silmaril.Formats.Sqlite.Integrity.Physical.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.Index

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity

theorem physicalGap?_eq_none_iff (db : Database) :
    physicalGap? db = none ↔ PhysicalSupported db := by
  simp only [physicalGap?, Option.map_eq_none_iff, List.find?_eq_none, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_not]
  exact ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩,
    fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

theorem logicalGap?_eq_none_iff (interp : Interpretation) (db : Database) :
    logicalGap? interp db = none ↔ LogicalSupported interp db := by
  simp only [logicalGap?, Option.map_eq_none_iff, List.find?_eq_none, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_not]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

theorem firstBadPage?_eq_none_iff (policy : Policy) (header : Header) (pages : List Page) :
    firstBadPage? policy header pages = none ↔
      ∀ entry ∈ pages.zipIdx 1, PageValid policy header entry.2 entry.1 := by
  simp only [firstBadPage?, Option.map_eq_none_iff, List.find?_eq_none, Bool.not_eq_true',
    Bool.not_eq_false, pageOk_iff]

private theorem bool_false {b : Bool} {p : Prop} (iff : b = true ↔ p) (h : ¬ p) : b = false := by
  cases b
  · rfl
  · exact absurd (iff.mp rfl) h

theorem physicalFailure?_eq_none_iff (policy : Policy) (db : Database) :
    physicalFailure? policy db = none ↔ PhysicalSpec policy db := by
  unfold physicalFailure?
  by_cases geometry : db.header.GeometryValid db.fileLength
  · simp only [(Header.geometryOk_iff _ _).mpr geometry, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    by_cases trailing : policy.trailing.Allows db.header db.fileLength
    · simp only [trailing, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases pageList : db.pages.length = db.header.pageCount
      · simp only [pageList, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          Option.map_eq_none_iff, firstBadPage?_eq_none_iff]
        exact ⟨fun pages => ⟨geometry, trailing, pageList, pages⟩, fun spec => spec.pages⟩
      · simp only [bne_iff_ne, ne_eq, pageList, not_false_eq_true, ↓reduceIte, reduceCtorEq,
          false_iff]
        exact fun spec => pageList spec.pageList
    · simp only [trailing, decide_false, Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff]
      exact fun spec => trailing spec.trailing
  · simp only [bool_false (Header.geometryOk_iff _ _) geometry, Bool.not_false, ↓reduceIte,
      reduceCtorEq, false_iff]
    exact fun spec => geometry spec.geometry

theorem quickFailure?_eq_none_iff (interp : Interpretation) (db : Database) :
    quickFailure? interp db = none ↔
      CatalogValid db (objects interp db) ∧ NotNullHolds db (objects interp db) := by
  unfold quickFailure?
  by_cases catalog : CatalogValid db (objects interp db)
  · simp only [(catalogOk_iff _ _).mpr catalog, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      catalog, true_and]
    by_cases notNull : NotNullHolds db (objects interp db) <;> simp [notNull]
  · simp only [bool_false (catalogOk_iff _ _) catalog, Bool.not_false, ↓reduceIte, reduceCtorEq,
      catalog, false_and]

theorem fullFailure?_eq_none_iff (interp : Interpretation) (db : Database) :
    fullFailure? interp db = none ↔
      (CatalogValid db (objects interp db) ∧ NotNullHolds db (objects interp db)) ∧
        (∀ index ∈ indexesOf (objects interp db), IndexCorresponds db (objects interp db) index) ∧
        (∀ index ∈ indexesOf (objects interp db), UniqueHolds db (objects interp db) index) := by
  unfold fullFailure?
  rw [← quickFailure?_eq_none_iff]
  cases quickFailure? interp db with
  | some failure => simp
  | none =>
    simp only [true_and]
    have indexes := @List.find?_eq_none _ (fun index => !indexOk db (objects interp db) index)
      (indexesOf (objects interp db))
    have unique := @List.find?_eq_none _ (fun index => !uniqueOk db (objects interp db) index)
      (indexesOf (objects interp db))
    simp only [Bool.not_eq_true', Bool.not_eq_false, indexOk_iff, uniqueOk_iff] at indexes unique
    cases h₁ : (indexesOf (objects interp db)).find?
        (fun index => !indexOk db (objects interp db) index) with
    | some index =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro all _
      rw [indexes.mpr all] at h₁; cases h₁
    | none =>
      simp only
      cases h₂ : (indexesOf (objects interp db)).find?
          (fun index => !uniqueOk db (objects interp db) index) with
      | some index =>
        simp only [reduceCtorEq, false_iff, not_and]
        intro _ all
        rw [unique.mpr all] at h₂; cases h₂
      | none => simp only [true_iff]; exact ⟨indexes.mp h₁, unique.mp h₂⟩

theorem failure?_eq_none_iff (profile : Profile) (policy : Policy) (interp : Interpretation)
    (db : Database) (physicalSupported : PhysicalSupported db) (physical : PhysicalSpec policy db)
    (logicalSupported : LogicalSupported interp db) :
    profile.failure? interp db = none ↔ profile.Spec policy interp db := by
  cases profile with
  | quick =>
    rw [Profile.failure?, quickFailure?_eq_none_iff, Profile.Spec]
    exact ⟨fun ⟨c, n⟩ => ⟨physicalSupported, physical, logicalSupported, c, n⟩,
      fun spec => ⟨spec.catalog, spec.notNull⟩⟩
  | full =>
    rw [Profile.failure?, fullFailure?_eq_none_iff, Profile.Spec]
    exact ⟨fun ⟨⟨c, n⟩, i, u⟩ => ⟨⟨physicalSupported, physical, logicalSupported, c, n⟩, i, u⟩,
      fun spec => ⟨⟨spec.quick.catalog, spec.quick.notNull⟩, spec.indexes, spec.unique⟩⟩

theorem spec_quick {profile : Profile} {policy : Policy} {interp : Interpretation}
    {db : Database} (spec : profile.Spec policy interp db) : QuickSpec policy interp db := by
  cases profile with
  | quick => exact spec
  | full => exact spec.quick

theorem check_pass_iff (profile : Profile) (policy : Policy) (interp : Interpretation)
    (db : Database) : check profile policy interp db = .pass ↔ profile.Spec policy interp db := by
  unfold check
  by_cases physicalSupported : PhysicalSupported db
  · rw [(physicalGap?_eq_none_iff db).mpr physicalSupported]
    by_cases physical : PhysicalSpec policy db
    · rw [(physicalFailure?_eq_none_iff policy db).mpr physical]
      by_cases logicalSupported : LogicalSupported interp db
      · rw [(logicalGap?_eq_none_iff interp db).mpr logicalSupported,
          ← failure?_eq_none_iff profile policy interp db physicalSupported physical
            logicalSupported]
        cases profile.failure? interp db <;> simp
      · cases gap : logicalGap? interp db with
        | none => exact absurd ((logicalGap?_eq_none_iff interp db).mp gap) logicalSupported
        | some g =>
          simp only [reduceCtorEq, false_iff]
          exact fun spec => logicalSupported (spec_quick spec).logicalSupported
    · cases failure : physicalFailure? policy db with
      | none => exact absurd ((physicalFailure?_eq_none_iff policy db).mp failure) physical
      | some f =>
        simp only [reduceCtorEq, false_iff]
        exact fun spec => physical (spec_quick spec).physical
  · cases gap : physicalGap? db with
    | none => exact absurd ((physicalGap?_eq_none_iff db).mp gap) physicalSupported
    | some g =>
      simp only [reduceCtorEq, false_iff]
      exact fun spec => physicalSupported (spec_quick spec).physicalSupported

theorem check_unsupported_iff (profile : Profile) (policy : Policy) (interp : Interpretation)
    (db : Database) : (∃ gap, check profile policy interp db = .unsupported gap) ↔
      ¬ PhysicalSupported db ∨ (PhysicalSpec policy db ∧ ¬ LogicalSupported interp db) := by
  unfold check
  rw [← physicalGap?_eq_none_iff, ← physicalFailure?_eq_none_iff, ← logicalGap?_eq_none_iff]
  cases physicalGap? db with
  | some g => simp
  | none =>
    cases physicalFailure? policy db with
    | some f => simp
    | none =>
      cases logicalGap? interp db with
      | some g => simp
      | none => cases profile.failure? interp db <;> simp

theorem check_invalid_iff (profile : Profile) (policy : Policy) (interp : Interpretation)
    (db : Database) : (∃ failure, check profile policy interp db = .invalid failure) ↔
      PhysicalSupported db ∧ ¬ profile.Spec policy interp db ∧
        (PhysicalSpec policy db → LogicalSupported interp db) := by
  rw [← check_pass_iff]
  unfold check
  rw [← physicalGap?_eq_none_iff, ← physicalFailure?_eq_none_iff, ← logicalGap?_eq_none_iff]
  cases physicalGap? db with
  | some g => simp
  | none =>
    cases physicalFailure? policy db with
    | some f => simp
    | none =>
      cases logicalGap? interp db with
      | some g => simp
      | none => cases profile.failure? interp db <;> simp

end Silmaril.Proofs.Formats.Sqlite.Integrity
