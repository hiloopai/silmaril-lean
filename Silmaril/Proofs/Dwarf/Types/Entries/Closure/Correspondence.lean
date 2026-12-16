module

public import Silmaril.Dwarf.Types.Entries.Closure.Defs
import Silmaril.Dwarf.Types.Thms

public section
namespace Silmaril.Proofs.Dwarf.Types.Entries.Closure

open Silmaril.Dwarf Silmaril.Dwarf.Types Silmaril.Dwarf.Types.Entries.Closure
open Info (Target)
variable {t : Table} {c : Entries.Context} {key : Nat → Nat} {ir : Compiler}
  {i j : Nat} {d : Target} {s : Shape}

theorem injective (h : t.Agrees key ir) (hi : i < t.targets.size)
    (hj : j < t.targets.size) (he : key i = key j) : i = j := by
  apply h.2.1.eq_of_getElem_eq (by simpa using hi) (by simpa using hj)
  simpa using he

theorem entry (h : t.Describes c) (hc : t.Agrees key ir)
    (hd : t.targets[i]? = some d) :
    ∃ shape fact, t.graph.lookup i = some shape ∧
      ir.shapes (key i) = some (shape.rename key) ∧ ir.facts (key i) = some fact ∧
      label? c d = some fact.label ∧ t.fact? i = some fact ∧
      PointerLink c d shape ∧
      match t.storage.sized.nodes[i]? with
      | none => fact.requirements = none ∧ shape.bytes = none ∧ t.storage.Opaque c d shape
      | some n => fact.requirements = some (n.alignment.bytes, n.slots.map
          Entries.Layout.Slot.requirement) ∧ n.shape = shape ∧ Sized t.storage.sized c d n := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hd
  obtain ⟨_, _, _, hl, sh, hg, hp, hn⟩ := h.2.2.2.2.2 ⟨i, hi⟩
  have hs : t.graph.lookup i = some sh := by simpa [Table.graph] using hg
  obtain ⟨f, hf, hcf⟩ := hc.2.2 ⟨i, hi⟩
  have he : t.fact? i = some f := by simpa using hf
  refine ⟨sh, f, hs, hc.1.entry hs, hcf, ?_, he, hp, ?_⟩
  · simp [Table.fact?, bind, Option.bind_eq_some_iff] at he
    grind
  · cases hm : t.storage.sized.nodes[i]? <;>
      simp [Table.fact?, bind, Option.bind_eq_some_iff, Storage.Evidence, hm] at he hn <;> grind

theorem pointer {b : Nat} (h : t.Describes c) (hc : t.Agrees key ir)
    (hd : t.targets[i]? = some d) (hs : t.graph.lookup i = some (.pointer b (some j))) :
    c.type? d = some (some j) ∧ ir.shapes (key i) = some (.pointer b (some (key j))) ∧
    ∃ x f, t.targets[j]? = some x ∧ label? c x = some f.label ∧
      t.fact? j = some f ∧ ir.facts (key j) = some f := by
  obtain ⟨sh, _, hg, hci, _, _, _, hp, _⟩ := entry h hc hd
  cases Option.some.inj (hg.symm.trans hs)
  have hj := (h.2.2.2.2.1.entry hs).1 j (by simp [Shape.refs])
  rw [← h.2.1] at hj
  have hx := Array.getElem?_eq_getElem hj
  obtain ⟨_, f, _, _, hf, hl, he, _⟩ := entry h hc hx
  exact ⟨hp, hci, _, f, hx, hl, he, hf⟩

theorem present {t : Table} {c : Entries.Context} {i : Nat} {d src : Info.Target}
    (h : t.Describes c) (hd : t.targets[i]? = some d) (hs : src ∈ sources d)
    (has : (src.die.attribute 0x49).isSome) : ∃ j, c.type? src = some (some j) := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hd
  have linked := (h.2.2.2.2.2 ⟨i, hi⟩).2.2.1 src hs
  cases he : c.type? src with
  | none => simp [he] at linked
  | some t =>
    cases t with
    | some j => exact ⟨j, rfl⟩
    | none =>
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp has
      simp [Entries.Context.type?, ha, bind, Option.bind_eq_some_iff] at he

theorem monotone {cat : Info.Catalog} {rs ts : List Info.Target} {x : Info.Target}
    (roots : ∀ d ∈ rs, d ∈ ts) (h : Reach cat rs x) : Reach cat ts x := by
  induction h with
  | root h => exact .root (roots _ h)
  | step _ e ih => exact .step ih e

end Silmaril.Proofs.Dwarf.Types.Entries.Closure
