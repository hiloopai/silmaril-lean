module

public import Silmaril.Dwarf.Info.Strings
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Info.Links

public section
namespace Silmaril.Proofs.Dwarf.Info

open Silmaril.Dwarf Silmaril.Dwarf.Info

theorem stringAt_sound {sections : Sections} {off : Wire.Offset} {bs : List UInt8}
    (ok : stringAt sections off = .ok bs) :
    ∃ data, sections off.sectionId = some data ∧ CStringAt data off.value bs := by
  unfold stringAt at ok
  split at ok
  · contradiction
  · rename_i c hc
    split at ok
    · contradiction
    · split at ok
      · cases ok
        exact ⟨c.data, ((Wire.resolve_iff ..).mp hc).1, by assumption⟩
      · contradiction

theorem stringOffset_sound {t : StringOffsets} {e : Wire.Endian} {i off : Nat}
    (ok : t.read e i = .ok off) : t.Entry e i off := by
  unfold StringOffsets.read at ok
  split at ok
  · contradiction
  · rename_i skipped c hc
    obtain ⟨_, _, _, data, lim, pos⟩ := (Wire.take_iff ..).mp hc
    cases hv : Wire.uint e t.format.offsetSize c with
    | error err => rw [hv] at ok; contradiction
    | ok pair =>
      obtain ⟨n, rest⟩ := pair
      rw [hv] at ok
      cases ok
      obtain ⟨s, ⟨sd, sp, sl, _, rl, rp⟩, bound, digits⟩ := (Wire.uint_iff ..).mp hv
      have := rest.bounded.1
      exact ⟨s, sd.trans data, sp.trans pos, by omega, by omega, bound, digits⟩

theorem string_sound {ctx : Context} {u : DebugUnit} {a : Attribute} {bs : List UInt8}
    (ok : ctx.string u a = .ok bs) : StringValue ctx u a bs := by
  unfold Context.string at ok
  unfold StringValue
  cases src : a.stringSource? with
  | none => simp [src] at ok
  | some mode =>
    cases mode with
    | literal xs => simp only [src] at ok; exact Except.ok.inj ok
    | localOffset off =>
      simp only [src] at ok
      exact stringAt_sound ok
    | supplementary n =>
      cases hs : ctx.catalog.supplementFor u.header.id.objectId with
      | error err => simp [src, hs, bind, Except.bind] at ok
      | ok obj =>
        simp only [src, hs, bind, Except.bind] at ok
        exact ⟨obj, supplementFor_sound hs, stringAt_sound ok⟩
    | indexed i =>
      cases ht : stringTable ctx.endian (ctx.sections u.header.id.objectId) u with
      | error err => simp [src, ht, bind, Except.bind] at ok
      | ok t =>
        cases hn : t.read ctx.endian i with
        | error err => simp [src, ht, hn, bind, Except.bind, Except.mapError] at ok
        | ok n =>
          simp only [src, ht, hn, bind, Except.bind, Except.mapError] at ok
          exact ⟨t, n, ht, stringOffset_sound hn, stringAt_sound ok⟩

private theorem forM_ok {α : Type} {f : α → Except Error Unit} {xs : List α} {x : α}
    (ok : xs.forM f = .ok ()) (mem : x ∈ xs) : f x = .ok () := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    change (f a >>= fun _ => xs.forM f) = .ok () at ok
    cases h : f a with
    | error err => rw [h] at ok; contradiction
    | ok val =>
      rw [h] at ok
      rcases List.mem_cons.mp mem with rfl | tail
      · exact h
      · exact ih ok tail

theorem checkStrings_sound {ctx : Context} {u : DebugUnit} {d : Die} {a : Attribute}
    (ok : ctx.checkStrings = .ok ()) (hu : u ∈ ctx.catalog.units) (hd : d ∈ u.entries)
    (ha : a ∈ d.attrs) (hc : Class.string ∈ formClasses u.header.version a.form) :
    ∃ bs, StringValue ctx u a bs := by
  unfold Context.checkStrings at ok
  have uok := forM_ok ok hu
  have dok := forM_ok uok hd
  have valid := forM_ok dok ha
  simp only [List.contains_iff_mem.mpr hc, ↓reduceIte] at valid
  cases hs : ctx.string u a with
  | error err => rw [hs] at valid; contradiction
  | ok bs => exact ⟨bs, string_sound hs⟩

end Silmaril.Proofs.Dwarf.Info
