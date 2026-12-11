module

public import Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.Schema.PrimaryDeclaration

open Silmaril.Formats.Sqlite.Schema
open Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration
open Silmaril.SQLite.Relational.Resolved

variable {fmt : Nat} {owner : String} {cols : InlinePrimary.Columns} {c : Clause cols.length}
  (r : Resolution fmt owner cols c) (L : Language)

theorem selected : resolve fmt owner cols c = .ok r := by
  unfold resolve
  rw [dite_eq_right (not_not.mpr r.modern), dite_eq_right (not_not.mpr r.ordinary),
    dite_eq_right (not_not.mpr ⟨r.plain, r.names⟩)]
  split
  · rename_i h; simp [r.resolved] at h
  · rename_i key h
    have : key = r.key := Option.some.inj (h.symm.trans r.resolved)
    subst key
    rw [dite_eq_left r.binary, dite_eq_left r.distinct]
    rfl

include r in
private theorem binds_term (x : Ordered String) (y : Ordered (Fin cols.length))
    (h : term? cols x = some y) : Binds cols x y := by
  simp only [term?, bind, Option.bind_eq_some_iff] at h
  obtain ⟨i, hi, hy⟩ := h
  cases Option.some.inj hy
  have found := List.find?_some hi
  have he : nameKey (cols.get i).name = nameKey x.value := beq_iff_eq.mp found
  exact ⟨fun j => ⟨fun hj => r.names (hj.trans he.symm), fun hj => hj ▸ he⟩, rfl, rfl⟩

theorem terms : List.Forall₂ (Binds cols) (c.terms cols).columns r.key.columns := by
  have h := r.resolved
  cases c with
  | onColumn p =>
    have eq : p.key = r.key := Option.some.inj h
    rw [← eq]
    exact .cons ⟨fun i => r.names.eq_iff, rfl, rfl⟩ .nil
  | onTable kind xs =>
    simp only [Clause.key?, bind, Option.bind_eq_some_iff] at h
    obtain ⟨first, hf, rest, hr, he⟩ := h
    rw [← Option.some.inj he]
    exact .cons (binds_term r _ _ hf)
      (List.Forall₂.imp (binds_term r) (List.mapM_eq_some_iff_forall₂.mp hr))

private theorem exception (deny : c.allowsAlias ≠ true) : r.key.first.direction = .desc := by
  cases c with
  | onTable _ _ => exact (deny rfl).elim
  | onColumn p =>
    have eq : p.key = r.key := Option.some.inj r.resolved
    rw [← eq]
    cases h : p.direction
    · simp [Clause.allowsAlias, h] at deny
    · exact h

theorem wf : (r.table L).WF where
  names := r.names
  types := fun i => by
    change TypeValid (cols.get i).type
    cases (cols.get i).type
    trivial
  supplied := ⟨r.key.first.value, rfl⟩
  ranked := ⟨fun _ => 0, fun _ => .supplied _⟩
  layout := by
    change Layout.Valid (r.table L) r.layout
    unfold Resolution.layout
    split
    · exact .clustered _ (fun _ _ => rfl)
    · split
      · rename_i h
        exact .alias _ _ rfl h.2.1
      · rename_i h
        exact .indexed _ (fun _ _ => rfl) (fun single int => exception r (fun a => h ⟨single, int, a⟩))

theorem inline_table {row} (e : InlinePrimary.Elaboration fmt row cols) :
    (ofInline e).table L = e.table L := by
  have same : (ofInline e).layout = e.primary.layout cols := by
    cases ht : e.primary.tree <;> simp [ht, Resolution.layout, Clause.tree, Resolution.AliasEligible, Clause.allowsAlias,
      ofInline, InlinePrimary.Inline.key, InlinePrimary.Inline.layout]
  simp only [Resolution.table, InlinePrimary.Elaboration.table, same]

end Silmaril.Proofs.Formats.Sqlite.Schema.PrimaryDeclaration
