module

public import Silmaril.Dwarf.Types.Entries.Closure.Defs
public import Silmaril.Dwarf.Info.Payload.Defs
import Silmaril.Proofs.Dwarf.Types.Entries.Closure.Plan
import Silmaril.Dwarf.Info.Thms
import Silmaril.Dwarf.Types.Thms

public section
namespace Silmaril.Proofs.Dwarf.Types.Entries.Closure

open Silmaril.Dwarf Silmaril.Dwarf.Types Silmaril.Dwarf.Types.Entries.Closure
open Info (Catalog Target)
variable {cat : Catalog} {roots : List Target} {d x : Target}
  {info : Info.Context} {o : BitOrigin} {p : Info.Profile} {t : Table}
  {rs : Requests} {key : Nat → Nat} {ir : Compiler} {i expected : Nat}

theorem type_of (h : typeOf cat d = .ok x) :
    d ∈ catalogEntries cat ∧ ∃ a ref, d.die.attribute 0x49 = some a ∧
      a.reference? = some ref ∧ Info.Resolved cat d.owner.header.id ref x := by
  unfold typeOf at h
  split at h
  · rename_i hd
    split at h
    · rename_i y hr
      cases Except.ok.inj h
      simp only [referent?, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨a, ha, r, he, ht⟩ := hr
      refine ⟨hd, a, r, ha, he, Info.resolve_iff.mp ?_⟩
      cases hx : cat.resolve d.owner.header.id r <;> simp_all [Except.toOption]
    · contradiction
  · contradiction

theorem extraction (h : extract info roots o p = .ok t) : t.Complies info roots o p := by
  unfold extract at h
  dsimp only at h
  split at h
  · contradiction
  rename_i hu
  split at h
  · contradiction
  rename_i hr
  split at h
  · contradiction
  rename_i ds hp
  split at h
  · contradiction
  split at h
  · rename_i hd
    cases Except.ok.inj h
    have units := Decidable.of_not_not hu
    have valid := Decidable.of_not_not hr
    have ht : ds.toArray = t.targets := hd.1
    refine ⟨valid.1, units.1, fun u h => Info.check_iff.mp (units.2 u h), ?_, ?_⟩
    · intro d
      rw [← ht, List.toList_toArray]
      exact exact_plan valid.2 hp
    · rw [← ht]
      exact hd
  · contradiction

theorem comparison :
    t.compare rs key ir = .ok () ↔ t.Binds rs key ∧ t.Agrees key ir := by
  unfold Table.compare
  grind

theorem verification {f : Table → Nat → Nat} (h : verify info rs o f ir p = .ok t) :
    t.Complies info (rs.map Prod.fst) o p ∧ t.Binds rs (f t) ∧ t.Agrees (f t) ir := by
  unfold verify at h
  cases he : extract info (rs.map Prod.fst) o p with
  | error e => simp [he, bind, Except.bind] at h
  | ok u =>
    cases hc : u.compare rs (f u) ir with
    | error e => simp [he, hc, bind, Except.bind] at h
    | ok v =>
      simp [he, hc, bind, Except.bind, pure, Except.pure] at h
      subst u
      exact ⟨extraction he, comparison.mp hc⟩

theorem root (hs : t.Complies info roots o p) (hb : t.Binds rs key) (ha : t.Agrees key ir)
    (hr : (d, expected) ∈ rs) :
    ∃ j, t.targets[j]? = some d ∧ t.graph.Correct j key ir.shapes expected := by
  obtain ⟨j, hj, he⟩ := Option.map_eq_some_iff.mp (hb.2 _ hr)
  obtain ⟨hi, eq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hj
  have hv := hs.2.2.2.2
  exact ⟨j, by rw [Array.getElem?_eq_getElem hi, of_decide_eq_true eq],
    hv.2.1 ▸ hi, he, hv.2.2.2.2.1, ha.1⟩

theorem bytes {sections : Info.Sections} {obj : Nat} {space : Info.Space}
    (h : t.Complies info roots o p)
    (decoded : Info.decode p info.endian sections obj space = .ok info.catalog.units) :
    ∃ data, sections space.sectionId = some data ∧ ∀ d ∈ t.targets.toList,
      d.die ∈ d.owner.entries ∧ Info.Payload.UnitBytes sections info.endian data d.owner := by
  obtain ⟨data, hd, hu⟩ := Info.Payload.decode_payloads decoded
  refine ⟨data, hd, ?_⟩
  intro d hm
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  simp only [Array.length_toList, Array.getElem_toList] at hi he
  subst d
  obtain ⟨owner, die, _⟩ := h.2.2.2.2.2.2.2.2.2 ⟨i, hi⟩
  exact ⟨die, hu _ owner⟩

end Silmaril.Proofs.Dwarf.Types.Entries.Closure
