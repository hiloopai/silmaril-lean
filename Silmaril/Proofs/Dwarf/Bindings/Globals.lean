module

public import Silmaril.Dwarf.Bindings.Globals.Defs
import Silmaril.Dwarf.Bindings.Graph.Thms
import Silmaril.Dwarf.Info.Thms
import Silmaril.Dwarf.Location.Thms
import Silmaril.Proofs.Dwarf.Bindings.Result
import Silmaril.Proofs.Dwarf.Bindings.Validation

public section
namespace Silmaril.Proofs.Dwarf.Bindings.Globals
open Silmaril.Dwarf Silmaril.Dwarf.Bindings Silmaril.Dwarf.Bindings.Globals
open Silmaril.Proofs.Dwarf.Bindings.Result

variable {cat : Info.Catalog} {p : Info.Profile} {tables : LocalTables} {pin : Info.Target}
variable {rows : List Row} {b : Row} {key : Key}

theorem project_sound {t : Info.Target} (ok : project cat tables t = .ok b) :
    b.id = Projection.identity t ∧ Describes cat tables t b := by
  simp only [project, bind_ok, ite_ok, pure_ok, throw, reduceCtorEq, false_and, exists_false,
    and_false, or_false] at ok
  obtain ⟨ps, chain, scope, declarations, name, hn, kind, hk, eq⟩ := ok
  subst b
  obtain ⟨links, nd⟩ := Projection.chain_sound chain
  exact ⟨rfl, ps, links, nd, scope, declarations, rfl, hn, hk, by simp⟩

private theorem objects {ds : List Info.Die}
    (ok : ds.mapM (fun d => project cat tables ⟨pin.owner, d⟩) = .ok rows) :
    rows.map Row.id = ds.map (Graph.idAt pin) ∧
    ∀ b ∈ rows, ∃ d ∈ ds, Describes cat tables ⟨pin.owner, d⟩ b := by
  induction ds generalizing rows with
  | nil => cases ok; simp
  | cons d ds ih =>
    simp only [List.mapM_cons, bind_ok] at ok
    obtain ⟨b, hb, tail, ht, eq⟩ := ok
    cases eq
    obtain ⟨order, rest⟩ := ih ht
    obtain ⟨key, desc⟩ := project_sound hb
    refine ⟨by simp [order, key, Graph.idAt, Projection.identity], ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | mem
    · exact ⟨d, by simp, desc⟩
    · obtain ⟨e, he, described⟩ := rest _ mem
      exact ⟨e, List.mem_cons_of_mem _ he, described⟩

theorem collect_complete (ok : collect cat p tables pin = .ok rows) :
    Complete cat p tables pin rows := by
  simp only [collect, bind_ok, ite_ok, throw, reduceCtorEq, false_and, exists_false,
    and_false, false_or, Decidable.not_not] at ok
  obtain ⟨ds, hd, root, ok⟩ := ok
  have tree := Graph.subtree_exact hd
  obtain ⟨order, all⟩ := objects (pin := pin) ok
  obtain ⟨checked, _, found, _, sub, below⟩ := tree
  obtain ⟨bounds, sorted⟩ := Info.entries_spans (checked _ (Info.target_mem found).1)
  have positions : pin.owner.entries.Pairwise (fun a b => a.pos < b.pos) :=
    sorted.imp_of_mem fun ha _ ab => Nat.lt_of_lt_of_le (bounds _ ha).2.1 ab
  refine ⟨⟨ds, Graph.subtree_exact hd⟩, root, ?_, ?_, ?_⟩
  · rw [order]
    exact List.pairwise_map.mpr (positions.sublist (List.filter_sublist.trans sub))
  · intro id
    simp only [order, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨d, ⟨mem, obj⟩, key⟩
      exact ⟨d, sub.subset mem, obj, key⟩
    · rintro ⟨d, mem, obj, key⟩
      have path := Graph.Below.child (Graph.Below.root (pin := pin)) mem (by rw [root]; exact obj.1)
      exact ⟨d, ⟨(below d).mpr ⟨mem, path⟩, obj⟩, key⟩
  · intro b hb
    obtain ⟨d, mem, desc⟩ := all _ hb
    exact ⟨d, sub.subset (List.mem_filter.mp mem).1, desc⟩

theorem find_sound {decl : Bool}
    (ok : find (collect cat p tables pin) decl key = .ok b) :
    ∃ xs, Complete cat p tables pin xs ∧ b.declaration = decl ∧
      Unique xs (fun r => r.matches decl key = true) b := by
  obtain ⟨xs, h, _, unique⟩ := (select_iff _ _ _ (fun _ nd => nd) _).mp ok
  have flag := unique.2.1
  simp only [Row.matches, Bool.and_eq_true, beq_iff_eq] at flag
  exact ⟨xs, collect_complete h, flag.1, unique⟩

theorem find_ambiguous {decl : Bool} (ok : collect cat p tables pin = .ok rows) :
    find (.ok rows) decl key = .error .ambiguous ↔
      ∃ a ∈ rows, ∃ b ∈ rows, a.matches decl key = true ∧ b.matches decl key = true ∧ a ≠ b := by
  have sorted := List.pairwise_map.mp (collect_complete ok).order
  have nd : rows.Nodup := sorted.imp (by intro a b lt eq; subst b; omega)
  exact select_ambiguous rows List.Nodup _ nd nd

theorem validate_sound {src : SectionInputs} {mode : Constant.Mode} {m : Location.Machine}
    {truth : Result Event} (ok : Globals.validate cat p src pin key mode m truth = .ok ()) :
    Globals.Correct cat p src pin key mode m truth := by
  simp only [Globals.validate, Result.bind_ok, mapError_ok, ite_ok, pure_ok, throw, reduceCtorEq,
    false_and, exists_false, and_false, false_or, or_false] at ok
  obtain ⟨b, hb, e, he, width, ⟨pc, obj, kind⟩, layout, ls, read, _, agrees, yes, _⟩ := ok
  obtain ⟨xs, full, flag, unique⟩ := find_sound hb
  rw [yes] at agrees
  exact ⟨xs, b, e, ls, full, unique, flag, he, width, pc, obj, kind,
    by cases h : e.expected.layout <;> simp_all, read, (Location.verifyAtPC_iff ..).mp agrees⟩

end Silmaril.Proofs.Dwarf.Bindings.Globals
end
