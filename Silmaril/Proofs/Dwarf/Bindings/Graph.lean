module

public import Silmaril.Dwarf.Bindings.Graph.Defs
import Silmaril.Dwarf.Bindings.Projection.Thms
import Silmaril.Dwarf.Info.Thms

public section
namespace Silmaril.Proofs.Dwarf.Bindings.Graph
open Silmaril.Dwarf Silmaril.Dwarf.Bindings Silmaril.Dwarf.Bindings.Graph

private theorem bind_ok {α β ε : Type} (r : Except ε α) (f : α → Except ε β) (v : β) :
    (r >>= f) = .ok v ↔ ∃ x, r = .ok x ∧ f x = .ok v := by
  cases r <;> simp [bind, Except.bind]

private theorem ite_ok {α ε : Type} (p : Prop) [Decidable p] (yes no : Except ε α) (v : α) :
    (if p then yes else no) = .ok v ↔
      (p ∧ yes = .ok v) ∨ (¬p ∧ no = .ok v) := by
  split <;> simp_all

private theorem pure_ok {α ε : Type} (x y : α) :
    (pure x : Except ε α) = .ok y ↔ x = y := by
  change Except.ok x = Except.ok y ↔ _
  simp

variable {cat : Info.Catalog} {p : Info.Profile} {pin : Info.Target} {ds : List Info.Die}

private theorem scan {xs : List Info.Die} {seen : List Nat}
    (inside : xs ⊆ pin.owner.entries) (sound : ∀ n ∈ seen, Below pin n) :
    seen ⊆ visit seen xs ∧ ∀ n ∈ visit seen xs, Below pin n := by
  induction xs generalizing seen with
  | nil => exact ⟨fun _ h => h, sound⟩
  | cons d xs ih =>
    have hd := inside (List.mem_cons_self ..)
    have rest : xs ⊆ pin.owner.entries := fun _ h => inside (List.mem_cons_of_mem _ h)
    simp only [visit]
    split
    next edge =>
      cases parent : d.parent with
      | none => simp [parent] at edge
      | some n =>
        have hn : n ∈ seen := by simpa [parent] using edge
        have child := Below.child (sound n hn) hd parent
        obtain ⟨sub, fresh⟩ := ih rest (seen := d.pos :: seen) (by simpa using And.intro child sound)
        exact ⟨fun _ h => sub (List.mem_cons_of_mem _ h), fresh⟩
    next => exact ih rest sound

private theorem complete {seen : List Nat} (start : pin.die.pos ∈ seen)
    (closed : Closed pin seen) {n : Nat} (below : Below pin n) : n ∈ seen := by
  induction below with
  | root => exact start
  | child _ mem parent ih => exact closed _ mem _ (by simp [parent]) ih

theorem subtree_exact (ok : subtree cat p pin = .ok ds) : Exact cat p pin ds := by
  simp only [subtree, bind_ok, ite_ok, pure_ok, throw, reduceCtorEq, false_and,
    exists_false, and_false, false_or, Decidable.not_not] at ok
  obtain ⟨wf, kind, actual, target, eq, isolated, closed, result⟩ := ok
  subst actual
  subst ds
  have units : cat.units.all (Info.DebugUnit.check p) := by simpa using wf
  refine ⟨fun u hu => Info.check_iff.mp (List.all_eq_true.mp units u hu),
    kind, Projection.target_sound target,
    isolated, List.filter_sublist, ?_⟩
  obtain ⟨sub, sound⟩ := scan (pin := pin) (xs := pin.owner.entries)
    (seen := [pin.die.pos]) (fun _ h => h) (by simpa using Below.root (pin := pin))
  intro d
  simp only [List.mem_filter, List.contains_iff_mem, and_congr_right_iff]
  intro _
  exact ⟨sound _, complete (sub (by simp)) closed⟩

theorem ids_exact (ok : Exact cat p pin ds) (r : Role) (id : DieId) :
    id ∈ ids pin ds r ↔ Candidate pin r id := by
  simp only [ids, List.mem_map, List.mem_filter, decide_eq_true_eq, ok.2.2.2.2.2, Candidate]
  grind

theorem ids_ordered (ok : Exact cat p pin ds) (r : Role) :
    (ids pin ds r).Pairwise (fun a b => a.offset < b.offset) := by
  obtain ⟨checked, _, found, _, sub, _⟩ := ok
  obtain ⟨bounds, sorted⟩ := Info.entries_spans (checked _ (Info.target_mem found).1)
  have order : pin.owner.entries.Pairwise (fun a b => a.pos < b.pos) :=
    sorted.imp_of_mem fun ha _ ab => Nat.lt_of_lt_of_le (bounds _ ha).2.1 ab
  exact List.pairwise_map.mpr (order.sublist (List.filter_sublist.trans sub))

end Silmaril.Proofs.Dwarf.Bindings.Graph
end
