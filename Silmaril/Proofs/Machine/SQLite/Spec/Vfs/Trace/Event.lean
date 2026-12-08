module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Defs

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SqliteVfs

variable {N N' N'' : Type}

/-! ## Event name transport -/

theorem Event.mapName_id (e : Event N) : e.mapName id = e := by
  obtain ⟨o, r⟩ := e
  cases o <;> rfl

theorem Event.mapName_comp (g : N' → N'') (f : N → N') (e : Event N) :
    e.mapName (g ∘ f) = (e.mapName f).mapName g := by
  obtain ⟨o, r⟩ := e
  cases o <;> rfl

theorem Event.vfsName_mapName (f : N → N') (e : Event N) :
    (e.mapName f).vfsName = f e.vfsName := by
  obtain ⟨o, r⟩ := e
  cases o <;> rfl

theorem Event.path_mapName (f : N → N') (e : Event N) :
    (e.mapName f).path = e.path := by
  obtain ⟨o, r⟩ := e
  cases o <;> rfl

theorem Event.response_mapName_heq (f : N → N') (e : Event N) :
    HEq (e.mapName f).response e.response := by
  obtain ⟨o, r⟩ := e
  cases o <;> rfl

theorem Event.respUnmapName_response_mapName (f : N → N') (e : Event N) :
    e.op.respUnmapName f (e.mapName f).response = e.response := by
  obtain ⟨o, r⟩ := e
  cases o <;> rfl

theorem Op.resp_mapName (f : N → N') (o : Op N) : (o.mapName f).Resp = o.Resp := by
  cases o <;> rfl

theorem Op.respUnmapName_respMapName (f : N → N') (o : Op N) (r : o.Resp) :
    o.respUnmapName f (o.respMapName f r) = r := by
  cases o <;> rfl

theorem Op.mapName_injective {f : N → N'} (hf : Function.Injective f) :
    Function.Injective (Op.mapName f) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [Op.mapName, Op.read.injEq, Op.write.injEq, Op.fileSize.injEq,
      reduceCtorEq] at h ⊢ <;>
    exact ⟨hf h.1, h.2⟩

theorem Event.mapName_injective {f : N → N'} (hf : Function.Injective f) :
    Function.Injective (Event.mapName f) := by
  rintro ⟨o₁, r₁⟩ ⟨o₂, r₂⟩ h
  obtain ⟨hop, hr⟩ := Event.mk.inj h
  cases Op.mapName_injective hf hop
  have hr' := congrArg (o₁.respUnmapName f) (eq_of_heq hr)
  simp only [Op.respUnmapName_respMapName] at hr'
  subst hr'
  rfl

theorem injective_of_event_mapName_injective {f : N → N'}
    (h : Function.Injective (Event.mapName f)) : Function.Injective f := by
  intro a b hab
  have he := @h ⟨.fileSize a "", .ok 0⟩ ⟨.fileSize b "", .ok 0⟩
    (by simp only [Event.mapName, Op.mapName, Op.respMapName]; rw [hab])
  exact congrArg Event.vfsName he

/-! ## Subtype restriction of events -/

theorem Event.toSubtype_mapName_val (p : N → Prop) (e : Event N) (h : p e.vfsName) :
    (e.toSubtype p h).mapName Subtype.val = e := by
  obtain ⟨o, r⟩ := e
  cases o <;> rfl

theorem Event.vfsName_toSubtype (p : N → Prop) (e : Event N) (h : p e.vfsName) :
    (e.toSubtype p h).vfsName = ⟨e.vfsName, h⟩ := by
  obtain ⟨o, r⟩ := e
  cases o <;> rfl

theorem Event.toSubtype?_map_mapName_val (p : N → Prop) [DecidablePred p] (e : Event N) :
    (e.toSubtype? p).map (Event.mapName Subtype.val) =
      if p e.vfsName then some e else none := by
  unfold Event.toSubtype?
  split <;> simp_all [Event.toSubtype_mapName_val]

theorem Event.toSubtype?_mapName_val (p : N → Prop) [DecidablePred p] (x : Event (Subtype p)) :
    (x.mapName Subtype.val).toSubtype? p = some x := by
  unfold Event.toSubtype?
  have hp : p (x.mapName Subtype.val).vfsName := by
    rw [Event.vfsName_mapName]; exact x.vfsName.2
  simp only [hp, dite_true, Option.some.injEq]
  obtain ⟨o, r⟩ := x
  cases o <;> rfl

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs
