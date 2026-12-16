module

public import Silmaril.Dwarf.Package.Units.Defs
import Silmaril.Dwarf.Info.Thms

public section
namespace Silmaril.Proofs.Dwarf.Package.Units

open Silmaril.Dwarf Silmaril.Dwarf.Package
variable {l : Local} {a b : Info.Attribute} {u : Info.DebugUnit} {base : Nat}
  {src : Input} {d : Directory} {key : Key} {p : Info.Profile} {r : UnitRow}

theorem string (h : l.attribute? a = some b) (hs : (Info.formClasses .v5 a.form).contains .string)
    (hf : a.form ≠ 0x17) :
    ∃ bs, b = ⟨a.name, 0x08, .octets bs⟩ ∧ Info.StringValue l.info l.raw a bs := by
  simp only [List.contains_iff_mem] at hs
  cases hv : l.info.string l.raw a with
  | error e => simp [Local.attribute?, hf, hs, hv, Except.toOption] at h
  | ok bs =>
    simp [Local.attribute?, hf, hs, hv, Except.toOption] at h
    exact ⟨bs, h.symm, Info.string_sound hv⟩

theorem offset (h : l.attribute? a = some b) (hf : a.form = 0x17) :
    ∃ off cls s pos, a.value = .unsigned off ∧
      Info.attributeClass .standard .v5 a.name a.form = some cls ∧ destination cls = some s ∧
      l.directory.translate? l.key ⟨s, off⟩ 1 = some pos ∧
      b = { a with value := .unsigned pos.value } := by
  cases he : a.value <;> simp [Local.attribute?, hf, he, bind, Option.bind_eq_some_iff] at h
  obtain ⟨cl, hc, s, hs, pos, hp, eq⟩ := h
  exact ⟨_, cl, s, pos, rfl, by simpa [hf] using hc, hs, hp, by simpa [hf] using eq.symm⟩

theorem events {xs ys : List Info.Event} (h : xs.mapM (l.event? base) = some ys) :
    (xs.filterMap Info.Event.die?).mapM (l.die? base) = some (ys.filterMap Info.Event.die?) := by
  induction xs generalizing ys with
  | nil => simp at h; simp [h]
  | cons e xs ih =>
    simp [List.mapM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, rest, hr, rfl⟩ := h
    cases e with
    | close =>
      simp [Local.event?] at ha
      subst a
      simpa [List.filterMap_cons, Info.Event.die?] using ih hr
    | entry d =>
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
      simp [Info.Event.die?, List.mapM_cons, hx, ih hr]

theorem view (h : l.view? base = some u) :
    ∃ pos, l.directory.translate? l.key ⟨.abbrev, l.raw.header.abbrevOffset⟩ 1 = some pos ∧
      u.header = { l.raw.header with id.start := base, stop := base + l.raw.header.stop,
                                      abbrevOffset := pos.value } ∧
      l.raw.entries.mapM (l.die? base) = some u.entries := by
  simp [Local.view?, bind, Option.bind_eq_some_iff] at h
  obtain ⟨pos, hp, root, hr, body, hb, rfl⟩ := h
  exact ⟨pos, hp, rfl, by simp [Info.DebugUnit.entries, List.mapM_cons, hr, events hb]⟩

theorem original (h : readUnit src d p key = .ok r) : r.key = key ∧ r.Backed src d p := by
  unfold readUnit at h
  split at h
  · contradiction
  rename_i cell hc
  split at h
  · contradiction
  · rename_i raw hu
    split at h
    · rename_i hid
      split at h
      · rename_i u hv
        cases Except.ok.inj h
        obtain ⟨bs, hbs, wf, enc⟩ := Info.decode_sound hu
        obtain ⟨bs', hbs', payload⟩ := Info.Payload.decode_payloads hu
        cases Option.some.inj (hbs.symm.trans hbs')
        exact ⟨rfl, cell, bs, hc, hbs, hid, wf.2.1, enc raw (by simp), payload raw (by simp), hv⟩
      · contradiction
    · contradiction
  · contradiction

end Silmaril.Proofs.Dwarf.Package.Units
