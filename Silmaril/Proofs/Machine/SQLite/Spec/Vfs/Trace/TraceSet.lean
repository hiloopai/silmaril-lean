module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Event
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Trace

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SqliteVfs

variable {N N' N'' : Type}

/-! ## Transport functoriality -/

theorem TraceSet.image_id (L : TraceSet N) : L.image id = L := by
  simp [TraceSet.image, Trace.mapName_id]

theorem TraceSet.image_comp (g : N' → N'') (f : N → N') (L : TraceSet N) :
    L.image (g ∘ f) = (L.image f).image g := by
  simp only [TraceSet.image, Set.image_image, Trace.mapName_comp]

theorem TraceSet.preimage_id (M : TraceSet N) : M.preimage id = M := by
  ext t; simp [TraceSet.preimage, Trace.mapName_id]

theorem TraceSet.preimage_comp (g : N' → N'') (f : N → N') (M : TraceSet N'') :
    M.preimage (g ∘ f) = (M.preimage g).preimage f := by
  ext t; simp [TraceSet.preimage, Trace.mapName_comp]

/-! ## Meets under transport -/

/-- Two events with distinct names and the same operation otherwise. -/
private def ev (b : Bool) : Event Bool := ⟨.fileSize b "db", .ok 0⟩

theorem TraceSet.image_inter_ne :
    ∃ L M : TraceSet Bool,
      TraceSet.image (fun _ => ()) (L ∩ M) ≠ L.image (fun _ => ()) ∩ M.image (fun _ => ()) := by
  refine ⟨{[ev true]}, {[ev false]}, fun h => ?_⟩
  have hmem : Trace.mapName (fun _ => ()) [ev true] ∈
      TraceSet.image (fun _ => ()) ({[ev true]} ∩ {[ev false]} : TraceSet Bool) := by
    rw [h]
    exact ⟨⟨_, rfl, rfl⟩, ⟨[ev false], rfl, rfl⟩⟩
  obtain ⟨t, ⟨h₁, h₂⟩, -⟩ := hmem
  rw [Set.mem_singleton_iff] at h₁ h₂
  rw [h₁] at h₂
  simp only [ev, List.cons.injEq, and_true] at h₂
  exact Bool.noConfusion (congrArg Event.vfsName h₂)

/-! ## Concatenation -/

theorem TraceSet.image_concat (f : N → N') (L M : TraceSet N) :
    (L.concat M).image f = (L.image f).concat (M.image f) := by
  unfold TraceSet.image TraceSet.concat
  exact Set.image_image2_distrib fun a b => by simp [Trace.mapName]

theorem TraceSet.preimage_concat (f : N → N') (L M : TraceSet N') :
    (L.concat M).preimage f = (L.preimage f).concat (M.preimage f) := by
  ext t
  simp only [TraceSet.preimage, TraceSet.concat, Set.mem_preimage, Set.mem_image2]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    obtain ⟨a', b', rfl, rfl, rfl⟩ := List.append_eq_map_iff.mp h
    exact ⟨a', ha, b', hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, ha, _, hb, by simp [Trace.mapName]⟩

theorem TraceSet.preimage_unit (f : N → N') :
    (TraceSet.unit : TraceSet N').preimage f = TraceSet.unit := by
  ext t; simp [TraceSet.preimage, TraceSet.unit, Trace.mapName]

theorem TraceSet.filterBy_concat (b : N → Bool) (L M : TraceSet N) :
    (L.concat M).filterBy b = (L.filterBy b).concat (M.filterBy b) := by
  unfold TraceSet.filterBy TraceSet.concat
  exact Set.image_image2_distrib fun a c => by simp [Trace.filterBy]

theorem TraceSet.restrict_concat (p : N → Prop) [DecidablePred p] (L M : TraceSet N) :
    (L.concat M).restrict p = (L.restrict p).concat (M.restrict p) :=
  TraceSet.filterBy_concat _ L M

theorem TraceSet.toSubtype_concat (p : N → Prop) [DecidablePred p] (L M : TraceSet N) :
    (L.concat M).toSubtype p = (L.toSubtype p).concat (M.toSubtype p) := by
  unfold TraceSet.toSubtype TraceSet.concat
  exact Set.image_image2_distrib fun a c => by simp [Trace.toSubtype]

/-! ## Filtering naturality -/

theorem TraceSet.image_filterBy (f : N → N') (b : N' → Bool) (L : TraceSet N) :
    (L.image f).filterBy b = (L.filterBy (b ∘ f)).image f := by
  simp only [TraceSet.image, TraceSet.filterBy, Set.image_image, Trace.mapName_filterBy]

theorem TraceSet.toSubtype_image_val (p : N → Prop) [DecidablePred p] (L : TraceSet N) :
    (L.toSubtype p).image Subtype.val = L.restrict p := by
  simp only [TraceSet.image, TraceSet.toSubtype, TraceSet.restrict, Set.image_image,
    Trace.toSubtype_mapName_val]

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs
