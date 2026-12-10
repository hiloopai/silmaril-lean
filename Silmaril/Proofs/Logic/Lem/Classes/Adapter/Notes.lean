module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Projections

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Proofs
open Elaboration (World Rules Component Extension)

variable {w v : World} {r : Rules}

theorem erased_iff (notes : List Note) (ns : Elaboration.Namespace) (c : Class) :
    c ∈ (inventory notes ns).context.erased ↔ Note.cls c [] ∈ notes := by
  have add (x : Inventory) (n : Note) :
      c ∈ (x.add n).context.erased ↔ Note.cls c [] = n ∨ c ∈ x.context.erased := by
    cases n with
    | cls d is =>
      by_cases h : c = d
      · subst d; cases is <;> simp [Inventory.add]
      · cases is <;> simp [Inventory.add, h]
    | factory | specification | definition | replacement => simp [Inventory.add]
  simp only [inventory, Inventory.visible]
  induction notes with
  | nil => simp
  | cons n ns ih => rw [List.foldr_cons, add, List.mem_cons]; exact or_congr Iff.rfl ih

theorem reports_unique {ctx p x y} (hx : Reports w ctx p x) (hy : Reports w ctx p y) : x = y := by
  obtain ⟨rs, hr, hx⟩ := hx
  obtain ⟨ts, ht, hy⟩ := hy
  cases table_unique hr ht
  rcases hx with ⟨miss, rfl⟩ | ⟨e, he, rfl⟩ <;> rcases hy with ⟨miss', rfl⟩ | ⟨f, hf, rfl⟩
  · rfl
  · exact (miss hf.derivable).elim
  · exact (miss' he.derivable).elim
  · rw [he.unique hf]

private theorem projection_notes {c is} (h : Projections c w is v)
    (hw : w.rules = some r) (hv : v.rules = some r) : v.notesFor hv = w.notesFor hw := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact ih hw hv

private theorem installs_notes {t s d info p n} (h : Installs t w s d info p v n)
    (hw : w.rules = some r) (hv : v.rules = some r) : v.notesFor hv = w.notesFor hw := by
  cases h with
  | cls _ _ _ _ hs => exact projection_notes hs hw hv
  | instanceDef | inactive | specification | replacement | value => rfl

theorem read_step {t D s d info p n} (i : Component (rules t) r D)
    (hr : w.rules = some r) (f : Extension w v) (h : Installs t w s d info p v n) :
    let hv := f.rules_eq.trans hr
    i.readNotes (w := v.prepend (i.note hv n)) hv = n :: i.readNotes hr := by
  intro hv
  rw [i.read_note hv n]
  simp only [Component.readNotes, installs_notes h hr hv]
  rfl

end Silmaril.Logic.Lem.Classes.Adapter.Proofs
