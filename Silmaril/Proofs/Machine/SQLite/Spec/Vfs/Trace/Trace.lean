module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Event

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs

open Silmaril.Machine.SQLite.Spec.Vfs

variable {N N' N'' : Type}

/-! ## Trace name transport -/

theorem Trace.mapName_id (t : Trace N) : t.mapName id = t := by
  have h : Event.mapName (N := N) id = id := funext Event.mapName_id
  simp [Trace.mapName, h]

theorem Trace.mapName_comp (g : N' → N'') (f : N → N') (t : Trace N) :
    t.mapName (g ∘ f) = (t.mapName f).mapName g := by
  rw [Trace.mapName, Trace.mapName, Trace.mapName, List.map_map]
  congr 1
  funext e
  exact Event.mapName_comp g f e

theorem Trace.vfsNames_mapName (f : N → N') (t : Trace N) :
    (t.mapName f).map Event.vfsName = (t.map Event.vfsName).map f := by
  simp [Trace.mapName, Function.comp_def, Event.vfsName_mapName]

theorem Trace.mapName_injective_iff {f : N → N'} :
    Function.Injective (Trace.mapName f) ↔ Function.Injective f := by
  unfold Trace.mapName
  rw [show (fun t : Trace N => List.map (Event.mapName f) t) = List.map (Event.mapName f) from rfl,
    List.map_injective_iff]
  exact ⟨injective_of_event_mapName_injective, Event.mapName_injective⟩

/-! ## Filters -/

theorem Trace.restrict_eq_filterBy_decide (p : N → Prop) [DecidablePred p] (t : Trace N) :
    t.restrict p = t.filterBy (fun n => decide (p n)) := rfl

theorem Trace.filterBy_eq_restrict (b : N → Bool) (t : Trace N) :
    t.filterBy b = t.restrict (fun n => b n = true) := by
  simp [Trace.restrict]

theorem Trace.mem_restrict (p : N → Prop) [DecidablePred p] (t : Trace N) (e : Event N) :
    e ∈ t.restrict p ↔ e ∈ t ∧ p e.vfsName := by
  simp [Trace.restrict, Trace.filterBy]

theorem Trace.restrict_restrict (p q : N → Prop) [DecidablePred p] [DecidablePred q]
    (t : Trace N) : (t.restrict p).restrict q = t.restrict (fun n => p n ∧ q n) := by
  simp [Trace.restrict, Trace.filterBy, List.filter_filter, Bool.and_comm]

theorem Trace.restrict_of_forall (p : N → Prop) [DecidablePred p] (t : Trace N)
    (h : ∀ e ∈ t, p e.vfsName) : t.restrict p = t := by
  simpa [Trace.restrict, Trace.filterBy] using h

theorem Trace.mapName_filterBy (f : N → N') (b : N' → Bool) (t : Trace N) :
    (t.mapName f).filterBy b = (t.filterBy (b ∘ f)).mapName f := by
  simp [Trace.mapName, Trace.filterBy, List.filter_map, Function.comp_def,
    Event.vfsName_mapName]

theorem Trace.mapName_restrict (f : N → N') (p : N' → Prop) [DecidablePred p] (t : Trace N) :
    (t.mapName f).restrict p = (t.restrict (fun n => p (f n))).mapName f :=
  Trace.mapName_filterBy f _ t

/-! ## Subtype restriction -/

theorem Trace.toSubtype_mapName_val (p : N → Prop) [DecidablePred p] (t : Trace N) :
    (t.toSubtype p).mapName Subtype.val = t.restrict p := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    have h := Event.toSubtype?_map_mapName_val p e
    simp only [Trace.toSubtype, Trace.mapName, Trace.restrict, Trace.filterBy,
      List.filterMap_cons, List.filter_cons] at ih ⊢
    by_cases he : p e.vfsName
    · simp only [he, ite_true, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      simp [hx, he, ih]
    · simp only [he, ite_false, Option.map_eq_none_iff] at h
      simp [h, he, ih]

theorem Trace.mapName_val_toSubtype (p : N → Prop) [DecidablePred p] (t : Trace (Subtype p)) :
    (t.mapName Subtype.val).toSubtype p = t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    simp only [Trace.toSubtype, Trace.mapName, List.map_cons, List.filterMap_cons,
      Event.toSubtype?_mapName_val] at ih ⊢
    rw [ih]

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs
