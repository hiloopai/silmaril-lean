module

public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Defs
import Silmaril.Logic.ACL2.Standard.ObjectOrder.Thms
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.Status.RecordUpdate

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.X86Run.Status
open Standard Object ObjectOrder

private def startsAfter (key entries : Object) : Prop :=
  entries = nil ∨ before key entries.car.car = true

private theorem startsAfter_trans {a b entries : Object} (h : before a b = true)
    (hb : startsAfter b entries) : startsAfter a entries :=
  hb.imp_right (before_trans h)

private theorem entriesP_cons_iff (rs : List FieldRule) (ps : FieldPredicates) (k v xs : Object) :
    entriesP rs ps (.cons (.cons k v) xs) = true ↔
      entriesP rs ps xs = true ∧
        (fieldRule rs k.car).fieldType.accepts ps v = true ∧
        v ≠ (fieldRule rs k.car).fallback ∧ startsAfter k xs := by
  by_cases h : xs = nil <;> simp [entriesP, startsAfter, h, and_assoc]

private theorem entriesP_nil (rs : List FieldRule) (ps : FieldPredicates) :
    entriesP rs ps nil = true := rfl

@[local simp] private theorem cons_ne_nil (a b : Object) : .cons a b ≠ nil := by
  intro h
  cases h

@[local simp] private theorem read_nil (p : RecordPrimitives) (key fallback : Object) :
    readEntries p key fallback nil = fallback := rfl

@[local simp] private theorem set_nil (p : RecordPrimitives) (key fallback val : Object) :
    setEntries p key fallback val nil = if val = fallback then nil else .cons (.cons key val) nil := rfl

@[local simp] private theorem keyBefore_eq (rs : List FieldRule) (ps : FieldPredicates) (a b : Object) :
    (recordPrimitives rs ps).keyBefore a b = before a b := rfl

private theorem entriesView (rs : List FieldRule) (ps : FieldPredicates) (xs : Object)
    (h : entriesP rs ps xs = true) : xs = nil ∨ ∃ k v tail, xs = .cons (.cons k v) tail := by
  cases xs with
  | cons entry tail =>
    cases entry <;> simp_all [entriesP, nil]
  | _ => exact Or.inl (of_decide_eq_true h)

private theorem read_of_startsAfter (rs : List FieldRule) (ps : FieldPredicates)
    (k fallback xs : Object) (h : startsAfter k xs) :
    readEntries (recordPrimitives rs ps) k fallback xs = fallback := by
  rcases h with rfl | h
  · rfl
  cases xs with
  | cons entry rest => simp_all [readEntries]
  | _ => rfl

private theorem setEntries_valid (rs : List FieldRule) (ps : FieldPredicates)
    (key val : Object)
    (hv : val = (fieldRule rs key.car).fallback ∨ (fieldRule rs key.car).fieldType.accepts ps val = true)
    (xs : Object) (hx : entriesP rs ps xs = true) :
    let updated := setEntries (recordPrimitives rs ps) key (fieldRule rs key.car).fallback val xs
    entriesP rs ps updated = true ∧
      ∀ k, before k key = true → startsAfter k xs → startsAfter k updated := by
  induction xs using Object.brecOn with
  | _ xs ih =>
    rcases entriesView rs ps xs hx with rfl | ⟨k, v, tail, rfl⟩
    · by_cases hd : val = (fieldRule rs key.car).fallback
      · simp [hd, startsAfter, entriesP_nil]
      · have ha := hv.resolve_left hd
        simp [hd, entriesP_cons_iff, ha, entriesP_nil, startsAfter]
    · obtain ⟨ht, ha, hnd, hb⟩ := (entriesP_cons_iff rs ps k v tail).mp hx
      by_cases hd : val = (fieldRule rs key.car).fallback
      · by_cases hlt : before key k = true
        · simpa [setEntries, hlt, hd] using
            And.intro hx (fun _ _ h => h :
              ∀ q, before q key = true → startsAfter q (.cons (.cons k v) tail) →
                startsAfter q (.cons (.cons k v) tail))
        · by_cases heq : key = k
          · subst k
            simpa [setEntries, before_irrefl, hd] using
              And.intro ht (fun q hq _ => startsAfter_trans (a := q) hq hb :
                ∀ q, before q key = true → startsAfter q (.cons (.cons key v) tail) → startsAfter q tail)
          · have hgt := (before_trichotomy key k).resolve_left hlt |>.resolve_left heq
            obtain ⟨valid, bound⟩ := ih.2.1 ht
            simp only [setEntries, car_cons, keyBefore_eq, hlt, heq, ↓reduceIte]
            constructor
            · exact (entriesP_cons_iff rs ps k v _).mpr ⟨valid, ha, hnd, bound k hgt hb⟩
            · intro q _ hq
              exact Or.inr (hq.resolve_left (by simp [nil]))
      · have haNew := hv.resolve_left hd
        by_cases hlt : before key k = true
        · simp [setEntries, hlt, hd, entriesP_cons_iff, hx, haNew, startsAfter]
          exact fun _ hq _ => hq
        · by_cases heq : key = k
          · subst k
            simp [setEntries, before_irrefl, hd, entriesP_cons_iff, ht, haNew, startsAfter]
            exact hb
          · have hgt := (before_trichotomy key k).resolve_left hlt |>.resolve_left heq
            obtain ⟨valid, bound⟩ := ih.2.1 ht
            simp only [setEntries, car_cons, keyBefore_eq, hlt, heq, ↓reduceIte]
            constructor
            · exact (entriesP_cons_iff rs ps k v _).mpr ⟨valid, ha, hnd, bound k hgt hb⟩
            · intro q _ hq
              exact Or.inr (hq.resolve_left (by simp [nil]))

private theorem readEntries_setEntries_other (rs : List FieldRule) (ps : FieldPredicates)
    (key val query fallback : Object) (hne : query ≠ key)
    (xs : Object) (hx : entriesP rs ps xs = true) :
    readEntries (recordPrimitives rs ps) query fallback
      (setEntries (recordPrimitives rs ps) key (fieldRule rs key.car).fallback val xs) =
    readEntries (recordPrimitives rs ps) query fallback xs := by
  induction xs using Object.brecOn with
  | _ xs ih =>
    rcases entriesView rs ps xs hx with rfl | ⟨k, v, tail, rfl⟩
    · by_cases hd : val = (fieldRule rs key.car).fallback
      · simp [hd]
      · by_cases hq : before query key = true <;>
          simp [readEntries, hd, hq, hne]
    · obtain ⟨ht, _, _, hb⟩ := (entriesP_cons_iff rs ps k v tail).mp hx
      by_cases hlt : before key k = true
      · by_cases hd : val = (fieldRule rs key.car).fallback
        · simp [setEntries, hlt, hd]
        · by_cases hq : before query key = true
          · simp [setEntries, readEntries, hlt, hd, hq, before_trans hq hlt]
          · simp [setEntries, readEntries, hlt, hd, hq, hne]
      · by_cases heq : key = k
        · subst k
          by_cases hd : val = (fieldRule rs key.car).fallback
          · by_cases hq : before query key = true
            · simpa [setEntries, readEntries, before_irrefl, hd, hq] using
                read_of_startsAfter rs ps query fallback tail (startsAfter_trans hq hb)
            · simp [setEntries, readEntries, before_irrefl, hd, hq, hne]
          · simp [setEntries, readEntries, before_irrefl, hd, hne]
        · simp [setEntries, readEntries, hlt, heq, ih.2.1 ht]
          rfl

theorem readOther (rs : List FieldRule) (ps : FieldPredicates) (key val query fallback state : Object)
    (hne : query ≠ key)
    (hv : val = (fieldRule rs key.car).fallback ∨ (fieldRule rs key.car).fieldType.accepts ps val = true) :
    let p := recordPrimitives rs ps
    readEntries p query fallback
        (toRecord p (InhibitWriter.setRecord p key (fieldRule rs key.car).fallback val state)).car =
      readEntries p query fallback (toRecord p state).car := by
  let p := recordPrimitives rs ps
  let old := toRecord p state
  have he : entriesP rs ps old.car = true ∧ recordP p old.cdr = false := by
    cases hs : recordP p state with
    | false => simp [old, toRecord, hs, car, cdr, entriesP_nil]
    | true =>
      cases state <;> simp_all [old, toRecord, recordP, p, recordPrimitives, car, cdr]
  let updated := setEntries p key (fieldRule rs key.car).fallback val old.car
  have valid : entriesP rs ps updated = true := (setEntries_valid rs ps key val hv old.car he.1).1
  have readEq := readEntries_setEntries_other rs ps key val query fallback hne old.car he.1
  change readEntries p query fallback updated = _ at readEq
  change readEntries p query fallback (toRecord p (if updated = nil then old.cdr
    else .cons updated old.cdr)).car = _
  rw [← readEq]
  by_cases h : updated = nil
  · simp [h, toRecord, he.2, car]
  · have recP : recordP p (.cons updated old.cdr) = true := by
      simp [recordP, show p.entriesP updated = true from valid, h, he.2]
    simp [h, toRecord, recP, car]

end Silmaril.Proofs.Logic.ACL2.X86Run.Status.RecordUpdate
