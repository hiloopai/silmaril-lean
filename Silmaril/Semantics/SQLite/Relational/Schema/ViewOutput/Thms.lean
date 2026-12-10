module

public import Silmaril.Semantics.SQLite.Relational.Schema.ViewOutput.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.Schema.ViewOutput.Binding

/-! Exact declaration, positional binding and output laws for single-source views. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Resolved.ViewOutput

variable {step : Type → Type} {r : Relations (language step)} {i : Fin r.tables.length}
  {name : String} {d : ViewDecl Query}

theorem resolve?_eq_some_iff (v : View (language step)) :
    resolve? r i name d = some v ↔ ∃ b : Admitted r i name d, b.view = v := by
  by_cases h : Admitted r i name d <;> simp [resolve?, h]

theorem resolve?_eq_none_iff :
    resolve? r i name d = none ↔ ¬Admitted r i name d := by
  simp [resolve?]

theorem column_name {L : Language} (t : Table L) {n : Nat} (w : n = t.width)
    (label : String) (e : SelectWhere.Expr (Fin n)) : (column t w label e).name = label := by
  cases e <;> rfl

namespace Admitted

variable (b : Admitted r i name d)

/-- Applies even to a column read only by the WHERE predicate. -/
theorem reference (j : Fin d.definition.scope.length) :
    nameKey (d.definition.scope.get j) = nameKey (r.tables[i].1.column (Fin.cast b.scopeWidth j)).name := by
  have h := congrArg (fun xs : List (List Char) => xs[j.val]?) b.scope
  simp [j.isLt] at h
  exact h.elim fun _ e => e

theorem reference_iff (h : r.tables[i].1.WF) (j : Fin d.definition.scope.length)
    (k : Fin r.tables[i].1.width) :
    nameKey (d.definition.scope.get j) = nameKey (r.tables[i].1.column k).name ↔
      Fin.cast b.scopeWidth j = k := by
  rw [b.reference j]
  exact h.names.eq_iff

theorem declaration : b.view.name = name ∧ b.view.query = d.definition ∧
    b.view.naming = (if d.columns.isEmpty then .inferred else .declared) :=
  ⟨rfl, rfl, rfl⟩

theorem outputNames : b.view.output.map OutputColumn.name = names d := by
  simp only [view, List.map_ofFn, Function.comp_def, column_name, List.ofFn_get]

theorem roundtrip : toDecl b.view = d := by
  unfold toDecl
  rw [b.declaration.2.1, b.declaration.2.2, b.outputNames]
  cases d with | mk cols q => cases cols <;> rfl

theorem projected (j : Fin (names d).length) :
    b.view.output[j.val]? = some (column r.tables[i].1 b.scopeWidth ((names d).get j)
      (d.definition.select.projection.get (Fin.cast b.width j))) := by
  simp [view, j.isLt]

theorem wf : b.view.WF where
  output := by
    have hn := b.outputNames
    exact ⟨fun h => b.nonempty (by simpa [h] using hn.symm),
      by simpa [← hn, List.map_map, Function.comp_def] using b.distinct⟩
  width := by simpa [view, language, Generated.language] using b.width

theorem entries : b.relations.entries = r.entries ++ [⟨.view, name, name⟩] := by
  simp [relations, Relations.entries, view, List.append_assoc]

theorem target_spec : b.target.name = name ∧ b.target.timing = .insteadOf ∧
    b.target.width = d.definition.arity := by
  simp [target, Target.name, Target.timing, Target.width, relations, view, b.width]

/-- No table trigger can address the new name, even under different ASCII casing. -/
theorem onlyInsteadOf (t : Target b.relations) (matchName : nameKey t.name = nameKey name) :
    t.timing = .insteadOf :=
  Proofs.SQLite.Schema.ViewOutput.onlyInsteadOf b t matchName

/-- Structural extension for a trigger-free schema. -/
theorem schemaWF (h : (Schema.mk r []).WF) : (Schema.mk b.relations []).WF :=
  Proofs.SQLite.Schema.ViewOutput.schemaWF b h b.wf b.entries

end Admitted
end Silmaril.SQLite.Relational.Resolved.ViewOutput
