module

public import Silmaril.Dwarf.Bindings.Inline.Defs
import Silmaril.Dwarf.Bindings.Graph.Thms
import Silmaril.Dwarf.Location.Thms
import Silmaril.Proofs.Dwarf.Bindings.Result

public section
namespace Silmaril.Proofs.Dwarf.Bindings.Inline
open Silmaril.Dwarf Silmaril.Dwarf.Bindings Silmaril.Dwarf.Bindings.Inline
open Silmaril.Proofs.Dwarf.Bindings.Result

variable {cat : Info.Catalog} {p : Info.Profile} {tables : LocalTables} {e : Evidence}
variable {s : Scope} {a : Info.Target} {b : Binding}

private theorem intervals_iff (pc : Nat) :
    (∃ r ∈ intervals s, r.Contains pc) ↔ s.code.Covers pc := by
  simp only [intervals, List.mem_map, Location.Span.Contains, Ranges.Covers, Span.Contains]
  grind

theorem node_sound {outer : Option Info.Target} (ok : node cat e s outer = .ok a) :
    Aligned cat e s outer a := by
  simp only [node, bind_ok, ite_ok, pure_ok, throw, reduceCtorEq, false_and,
    exists_false, and_false, false_or, or_false] at ok
  obtain ⟨w, hw, t, ht, _, ha, ps, chain, ⟨u, v⟩, shape, _, attr, scope, rfl⟩ := ok
  obtain ⟨follows, unique⟩ := Projection.chain_sound chain
  exact ⟨w, t, ps, hw, Projection.target_sound ht, Projection.target_sound ha, u, v,
    follows, unique, shape, attr, fun pc =>
      (intervals_iff pc).symm.trans ((Location.sameScope_iff ..).mp scope pc)⟩

theorem align_sound (ok : align cat e s = .ok a) : Path cat e s a := by
  induction s generalizing a with
  | subprogram => exact .physical (node_sound ok)
  | lexical _ _ _ ih =>
    obtain ⟨_, parent, child⟩ := (bind_ok ..).mp ok
    exact .block (ih parent) (node_sound child)
  | inlined _ _ _ ih =>
    obtain ⟨_, parent, child⟩ := (bind_ok ..).mp ok
    exact .inlineCall (ih parent) (node_sound child)

theorem project_sound {id : DieId} (ok : project cat p tables e id = .ok b) :
    b.entity.die = id ∧ Projection.Describes cat tables id b ∧ Attached cat e b := by
  simp only [project, bind_ok, ite_ok, pure_ok, throw, reduceCtorEq, false_and,
    exists_false, and_false, or_false] at ok
  obtain ⟨_, hb, a, aligned, t, ht, ps, chain, entity, children, rfl⟩ := ok
  refine ⟨congrArg Entity.die entity, (projectLocal_sound hb).2, a, t, ps, align_sound aligned,
    ?_, (Projection.chain_sound chain).1, congrArg Entity.source entity, children⟩
  rw [entity]
  exact Projection.target_sound ht

private theorem coverage {outer : Option Info.Target} (h : Aligned cat e s outer a) (pc : Nat) :
    s.code.Covers pc ↔ ∃ w, e s.die = .ok w ∧ ∃ r ∈ w.code, r.Contains pc := by
  obtain ⟨w, _, _, hw, _, _, _, _, _, _, _, _, extent⟩ := h
  simpa [hw] using extent pc

theorem active_iff (aligned : Path cat e s a) (pc : Nat) :
    s.Active pc ↔ Live e s pc := by
  induction aligned with
  | physical h => simpa [Scope.Active, Scope.path, Live] using coverage h pc
  | block _ h ih | inlineCall _ h ih =>
    simpa only [Scope.Active, Scope.path, Live, List.forall_mem_cons] using
      and_congr (coverage h pc) ih

private theorem locals {ids : List DieId} {bs : List Binding}
    (ok : ids.mapM (project cat p tables e) = .ok bs) :
    bs.map (fun b => b.entity.die) = ids ∧
    ∀ b ∈ bs, Projection.Describes cat tables b.entity.die b ∧ Attached cat e b := by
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

theorem collect_complete {pin : Info.Target} {bs : List Binding}
    (ok : collect cat p tables pin e = .ok bs) : Complete cat p tables pin e bs := by
  simp only [collect, bind_ok, ite_ok, pure_ok, throw, reduceCtorEq, false_and,
    exists_false, and_false, false_or, Decidable.not_not] at ok
  obtain ⟨ds, hd, tag, _, defining, _, _, _, _, _, _, _, hb, valid, rooted, rfl⟩ := ok
  have tree := Graph.subtree_exact hd
  obtain ⟨order, all⟩ := locals hb
  refine ⟨⟨ds, tree⟩, tag, defining, rooted, valid, ?_, all⟩
  rw [order]
  exact Graph.ids_exact tree .definition

end Silmaril.Proofs.Dwarf.Bindings.Inline
end
