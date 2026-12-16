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

end Silmaril.Proofs.Dwarf.Bindings.Inline
end
