module

public import Silmaril.Semantics.SQLite.Relational.Schema.ViewOutput.Defs

public section

namespace Silmaril.Proofs.SQLite.Schema.ViewOutput

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.Resolved
open Silmaril.SQLite.Relational.Resolved.ViewOutput

variable {step : Type → Type} {r : Relations (language step)} {i : Fin r.tables.length}
  {name : String} {d : ViewDecl Query} (b : Admitted r i name d)

theorem onlyInsteadOf (t : Target b.relations) (matchName : nameKey t.name = nameKey name) :
    t.timing = .insteadOf := by
  have distinct (j : Fin r.tables.length) : nameKey r.tables[j].1.name ≠ nameKey name := by
    intro same
    apply b.fresh
    have mem : (⟨.table r.tables[j].1.layout.tree, r.tables[j].1.name, r.tables[j].1.name⟩ : Entry)
        ∈ r.entries := by
      unfold Relations.entries
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨r.tables[j], List.get_mem _ j, List.mem_cons_self⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, mem, same⟩))
  cases t with
  | before j | after j => exact (distinct j matchName).elim
  | insteadOf _ => rfl

theorem schemaWF (h : (Schema.mk r []).WF) (wf : b.view.WF)
    (entries : b.relations.entries = r.entries ++ [⟨.view, name, name⟩]) :
    (Schema.mk b.relations []).WF where
  tables := h.tables
  roles := h.roles
  createdNames := h.createdNames
  virtuals := h.virtuals
  views := by
    intro v hv
    rcases List.mem_append.mp hv with old | new
    · exact h.views _ old
    · have := List.mem_singleton.mp new
      subst v
      exact ⟨b.allowed, wf⟩
  triggerNames := by simp
  names := by
    have hn := (List.nodup_concat _ (nameKey name)).mpr ⟨b.fresh, h.names⟩
    simpa only [entries, List.map_append, List.map_singleton, List.concat_eq_append,
      List.cons_append] using hn
  triggers := by simp

end Silmaril.Proofs.SQLite.Schema.ViewOutput
