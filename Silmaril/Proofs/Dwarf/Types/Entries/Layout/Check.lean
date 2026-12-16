module

public import Silmaril.Dwarf.Types.Entries.Layout.Defs
import Silmaril.Dwarf.Types.Thms
import Silmaril.Dwarf.Info.Thms

public section
namespace Silmaril.Proofs.Dwarf.Types.Entries.Layout

open Silmaril.Dwarf Silmaril.Dwarf.Types Silmaril.Dwarf.Types.Entries
open Silmaril.Dwarf.Types.Entries.Layout

variable {c : Context} {t : Table} {src : Info.UnitId} {ref : Info.Reference}
  {key : Nat → Nat} {ir : Compiler} {expected root i : Nat} {n : Node}

theorem extraction (h : extract c = .ok t) : t.Complies c := by
  unfold extract at h
  split at h
  · contradiction
  rename_i hu
  split at h
  · contradiction
  split at h
  · rename_i hd
    cases Except.ok.inj h
    exact ⟨fun u h => Info.check_iff.mp (Decidable.of_not_not hu u h), hd⟩
  · contradiction

theorem comparison :
    t.compare root key ir expected = .ok () ↔ t.Correct root key ir expected := by
  rw [Table.Correct, ← Graph.validate_iff]
  unfold Table.compare
  cases t.graph.validate root key ir.shapes expected <;> simp <;> grind

theorem verification :
    verify c src ref key ir expected = .ok (root, t) ↔
      c.link? src ref = some root ∧ extract c = .ok t ∧ t.Correct root key ir expected := by
  rw [← comparison]
  unfold verify
  cases c.link? src ref <;> cases extract c <;> simp [bind, Except.bind]
  split <;> simp_all [pure, Except.pure] <;> grind

theorem node (h : t.Complies c) (hc : t.Correct root key ir expected)
    (hn : t.nodes[i]? = some n) :
    ir.shapes (key i) = some (n.shape.rename key) ∧
    ir.requirements (key i) = some (n.alignment.bytes, n.slots.map Slot.requirement) ∧
    ∃ d, c.targets[i]? = some d ∧ n.Describes c t d := by
  have hs : t.graph.lookup i = some n.shape := by
    simp [Table.graph, Graph.lookup, hn]
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hn
  obtain ⟨d, hd, _, _, desc⟩ := h.2.2.2.2 ⟨i, hi⟩
  exact ⟨hc.1.2.2.2.entry hs, hc.2 ⟨i, hi⟩, d, by simpa using hd, desc⟩

theorem slot {d : Info.Target} {k : RecordKind} {b j : Nat} {ms : List Member} {f : Slot}
    (hn : n.Describes c t d) (hs : n.shape = .record k b ms) (hf : n.slots[j]? = some f) :
    ms[j]? = some f.member ∧ ∃ x, (children d)[j]? = some x ∧
      f.Describes c t x k b n.alignment.bytes := by
  have hr := hn.2.2
  rw [hs] at hr
  obtain ⟨_, _, _, he, _, slots⟩ := hr
  refine ⟨by simp [he, hf], ?_⟩
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨x, hx, desc⟩ := slots ⟨j, hj⟩
  exact ⟨x, by simpa using hx, desc⟩

theorem requirements {f : Slot} {d : Info.Target} {k : RecordKind} {b p : Nat}
    (h : f.Describes c t d k b p) (hc : t.Matches key ir) (hw : f.member.bitField = false) :
    ∃ a natural rs, f.alignment = some a ∧ a.Reports d natural ∧
      ir.requirements (key f.member.typeId) = some (natural, rs) ∧
      Compatible p (f.member.start / 8) a.bytes natural := by
  obtain ⟨_, _, target, ht, _, _, _, ha⟩ := h
  have he : t.nodes[f.member.typeId]? = some target := by simpa using ht
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp he
  unfold Slot.Aligned at ha
  cases hf : f.alignment with
  | none => simp [hf, hw] at ha
  | some a =>
    rw [hf] at ha
    exact ⟨a, _, _, rfl, ha.2.1, hc ⟨_, hi⟩, ha.2.2⟩

theorem correspondence {k : RecordKind} {b j : Nat} {ms : List Member} {f : Slot}
    (h : t.Complies c) (hc : t.Correct root key ir expected) (hn : t.nodes[i]? = some n)
    (hs : n.shape = .record k b ms) (hf : n.slots[j]? = some f) :
    ∃ d x s rs, c.targets[i]? = some d ∧ (children d)[j]? = some x ∧
      f.Describes c t x k b n.alignment.bytes ∧
      ir.shapes (key i) = some s ∧ s.select? (.field j) = some (f.member.span.rename key) ∧
      ir.requirements (key i) = some (n.alignment.bytes, rs) ∧ rs[j]? = some f.requirement := by
  obtain ⟨s, rs, d, hd, hdsc⟩ := node h hc hn
  obtain ⟨hm, x, hx, desc⟩ := slot hdsc hs hf
  refine ⟨d, x, _, _, hd, hx, desc, s, ?_, rs, by simp [hf]⟩
  simp [hs, Shape.rename, Shape.select?, hm, Member.span, Span.rename]

end Silmaril.Proofs.Dwarf.Types.Entries.Layout
