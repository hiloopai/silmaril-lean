module

public import Silmaril.Dwarf.Bindings.Slice.Defs
import Silmaril.Dwarf.Bindings.Graph.Thms
import Silmaril.Proofs.Dwarf.Bindings.Result

public section
namespace Silmaril.Proofs.Dwarf.Bindings.Slice
open Silmaril.Dwarf Silmaril.Dwarf.Bindings Silmaril.Dwarf.Bindings.Slice
open Silmaril.Proofs.Dwarf.Bindings.Result

variable {cat : Info.Catalog} {p : Info.Profile} {tables : LocalTables} {pin : Info.Target}
variable {rows : Rows} {b : Binding} {pc : Nat} {key : Key}

theorem project_sound {id : DieId} (ok : project cat p tables id = .ok b) :
    b.entity.die = id ∧ Projection.Describes cat tables id b ∧ Linked cat b := by
  simp only [project, bind_ok, ite_ok, pure_ok, throw, reduceCtorEq, false_and,
    exists_false, and_false, false_or, Decidable.not_not] at ok
  obtain ⟨_, hb, t, ht, ps, chain, entity, _, linked, rfl⟩ := ok
  refine ⟨congrArg Entity.die entity, (projectLocal_sound hb).2, t, ps,
    ?_, (Projection.chain_sound chain).1, congrArg Entity.source entity, linked⟩
  rw [entity]
  exact Projection.target_sound ht

private theorem locals {ids : List DieId} {bs : List Binding}
    (ok : ids.mapM (project cat p tables) = .ok bs) :
    bs.map (fun b => b.entity.die) = ids ∧
    ∀ b ∈ bs, Projection.Describes cat tables b.entity.die b ∧ Linked cat b := by
  induction ids generalizing bs with
  | nil => cases ok; simp
  | cons id ids ih =>
    simp only [List.mapM_cons, bind_ok] at ok
    obtain ⟨b, hb, tail, ht, eq⟩ := ok
    cases eq
    obtain ⟨order, rest⟩ := ih ht
    obtain ⟨key, desc, linked⟩ := project_sound hb
    simp [order, key, desc, linked]
    exact rest

theorem collect_complete (ok : collect cat p tables pin = .ok rows) :
    Complete cat p tables pin rows := by
  simp only [collect, bind_ok, ite_ok, pure_ok, throw, reduceCtorEq, false_and,
    exists_false, and_false, false_or, Decidable.not_not] at ok
  obtain ⟨ds, hd, tag, _, defining, _, _, _, _, bs, hb, cs, hc, valid, anchored, rfl⟩ := ok
  have tree := Graph.subtree_exact hd
  obtain ⟨orderB, allB⟩ := locals hb
  obtain ⟨_, validC, orderC, allC⟩ := projectCalls_sound hc
  refine ⟨⟨ds, tree⟩, tag, defining, anchored, valid, validC, ?_, allB, allC⟩
  intro r
  have order : (Rows.mk bs cs (Graph.ids pin ds .declaration)).ids r = Graph.ids pin ds r := by
    cases r <;> first | exact orderB | exact orderC | rfl
  rw [order]
  exact ⟨Graph.ids_ordered tree r, Graph.ids_exact tree r⟩

theorem findLocal_sound (ok : findLocal cat p tables pin pc key = .ok b) :
    ∃ xs, Complete cat p tables pin xs ∧ Unique xs.locals (Binding.Matches pc key) b ∧
      Linked cat b ∧ b.owner.Active pc := by
  obtain ⟨bs, rows, _, unique⟩ := (lookup_iff ..).mp ok
  cases h : collect cat p tables pin with
  | error _ => simp [h, Except.map] at rows
  | ok xs =>
    simp [h, Except.map] at rows
    subst bs
    have all := collect_complete h
    exact ⟨xs, all, unique, (all.objects b unique.1).2, lookup_active ok⟩

theorem findLocal_ambiguous (ok : collect cat p tables pin = .ok rows) :
    findLocal cat p tables pin pc key = .error .ambiguous ↔
      ∃ a ∈ rows.locals, ∃ b ∈ rows.locals,
        Binding.Matches pc key a ∧ Binding.Matches pc key b ∧ a ≠ b := by
  unfold findLocal
  rw [ok]
  exact lookup_ambiguous _ _ _ (collect_complete ok).validLocals

end Silmaril.Proofs.Dwarf.Bindings.Slice
end
