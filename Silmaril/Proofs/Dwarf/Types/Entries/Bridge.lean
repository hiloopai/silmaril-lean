module

public import Silmaril.Dwarf.Types.Entries.Defs
import Silmaril.Dwarf.Types.Thms
import Silmaril.Dwarf.Info.Thms
import Silmaril.Dwarf.Location.Thms

public section
namespace Silmaril.Proofs.Dwarf.Types.Entries

open Silmaril.Dwarf Silmaril.Dwarf.Types Silmaril.Dwarf.Types.Entries

variable {c : Context} {src : Info.UnitId} {ref : Info.Reference} {g : Graph}
  {i expected : Nat} {key : Nat → Nat} {abi : ABI}

theorem link (h : c.link? src ref = some i) :
    ∃ t, c.targets[i]? = some t ∧ Info.Resolved c.catalog src ref t := by
  unfold Context.link? at h
  cases hr : c.catalog.resolve src ref with
  | error e => simp [hr, Except.toOption] at h
  | ok t =>
    simp [hr, Except.toOption] at h
    obtain ⟨hi, heq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
    exact ⟨t, by rw [Array.getElem?_eq_getElem hi, of_decide_eq_true heq],
      Info.resolve_iff.mp hr⟩

theorem type_link {d : Info.Target} (h : c.type? d = some (some i)) :
    ∃ a r t, d.die.attribute 0x49 = some a ∧ a.reference? = some r ∧
      c.targets[i]? = some t ∧ Info.Resolved c.catalog d.owner.header.id r t := by
  unfold Context.type? at h
  cases ha : d.die.attribute 0x49 with
  | none => simp [ha] at h
  | some a =>
    simp [ha, bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, hi⟩ := h
    obtain ⟨t, ht, hres⟩ := link hi
    exact ⟨a, r, t, rfl, hr, ht, hres⟩

theorem member {d : Info.Target} {bytes : Nat} {m : Member}
    (h : c.member? g bytes d = some m) :
    ∃ a n, c.attributes? d = some a ∧ g.bytes a.typeId = some n ∧
      a.Places (version d) c.origin bytes n m := by
  simp only [Context.member?, bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, n, hn, hm⟩ := h
  exact ⟨a, n, ha, hn, (MemberAttrs.normalize?_iff ..).mp hm⟩

theorem verify (h : c.verify src ref g key abi expected = .ok i) :
    c.Correct src ref g i key abi expected := by
  unfold Context.verify at h
  split at h
  · contradiction
  rename_i units
  split at h
  · contradiction
  rename_i root hr
  split at h
  · contradiction
  rename_i repro
  split at h
  · contradiction
  rename_i hg
  cases Except.ok.inj h
  exact ⟨fun u hu => Info.check_iff.mp (Decidable.of_not_not units u hu), link hr,
    Decidable.of_not_not repro, Graph.validate_iff.mp hg⟩

theorem field {q : FieldQuery} {m : Location.Machine} {fb : Option Nat}
    (h : c.verifyField src ref g key abi expected q m fb = .ok true) :
    c.origin = .low ∧ (∃ root, c.Correct src ref g root key abi expected) ∧
      q.TrueAt abi expected m fb := by
  unfold Context.verifyField at h
  cases hr : c.verify src ref g key abi expected with
  | error e => simp [hr, Except.mapError, bind, Except.bind] at h
  | ok root =>
    have hc := verify hr
    simp [hr, Except.mapError, bind, Except.bind] at h
    split at h
    next ho =>
      cases hs : project? g.lookup root q.path with
      | none => simp [hs] at h
      | some s =>
        simp only [hs] at h
        split at h
        next ht =>
          refine ⟨ho, ⟨root, hc⟩, s.rename key, ?_, ht, ?_⟩
          · rw [hc.2.2.2.project_eq, hs]; rfl
          · apply (Location.verify_iff (q.locate s) m fb (q.expected s)).mp
            cases hv : Location.verify (q.locate s) m fb (q.expected s) <;> simp_all
        next => cases h
    next => contradiction

end Silmaril.Proofs.Dwarf.Types.Entries
