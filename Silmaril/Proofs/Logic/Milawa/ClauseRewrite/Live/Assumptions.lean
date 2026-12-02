module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Assumptions.Defs
public import Silmaril.Logic.Milawa.Level8.Thms

public section

namespace Silmaril.Milawa.ClauseRewrite.Live.Proofs

open Level8 (Trace)
open Level8.EqTrace (Tree)

theorem lookup_rhs {set : Eqset} {term : Term} {tree : Tree}
    (found : set.lookup term = some tree) : tree.ends.rhs = term := by
  unfold Eqset.lookup at found
  split at found
  · contradiction
  · exact eq_of_beq (List.find?_some (p := fun candidate : Tree => candidate.ends.rhs == term) found)

private theorem row_lookup_exists {rows : List Eqset} {term : Term} {tree : Tree}
    (found : rows.findSome? (·.lookup term) = some tree) :
    ∃ row ∈ rows, row.lookup term = some tree := by
  induction rows with
  | nil => contradiction
  | cons row rows ih =>
    cases first : row.lookup term with
    | none =>
      have tail : rows.findSome? (·.lookup term) = some tree := by
        simpa [List.findSome?, first] using found
      obtain ⟨row', member, selected⟩ := ih tail
      exact ⟨row', List.mem_cons_of_mem _ member, selected⟩
    | some firstTrace =>
      have same : firstTrace = tree := by simpa [List.findSome?, first] using found
      exact ⟨row, List.mem_cons_self, same ▸ first⟩

theorem tryEquiv_rhs {database : Eqdatabase} {term : Term} {iffp : Bool} {tree : Tree}
    (found : database.tryEquiv term iffp = some tree) : tree.ends.rhs = term := by
  obtain ⟨_, _, selected⟩ := row_lookup_exists found
  exact lookup_rhs selected

theorem extend_preserves_contradiction {database next : Eqdatabase} {world : World} {term : Term}
    {tree : Tree} (previous : database.contradiction = some tree)
    (extended : database.extend world term = some next) : next.contradiction = some tree := by
  by_cases empty : (assumptionSeeds world term).isEmpty = true
  · simp only [Eqdatabase.extend, empty, ite_true] at extended
    cases extended
    exact previous
  · simp only [Eqdatabase.extend, empty, Option.bind_eq_bind] at extended
    obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp extended
    obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp remaining
    cases result
    simp [previous]

theorem assumeLeft_spec {assms next : Assumptions} {world : World} {term : Term}
    (extended : assms.assumeLeft world term = some next) :
    next.box = Level8.RewriteIf.prepend term assms.box ∧
      assms.database.extend world term = some next.database := by
  cases db : assms.database.extend world term with
  | none => simp [Assumptions.assumeLeft, db] at extended
  | some database =>
    simp [Assumptions.assumeLeft, db] at extended
    subst next
    exact ⟨rfl, rfl⟩

theorem assumption_trace_spec {assms : Assumptions} {term : Term} {iffp : Bool} {trace : Trace}
    (built : assms.trace term iffp = some trace) :
    ∃ tree, assms.database.tryEquiv term iffp = some tree ∧ tree.ends.rhs = term ∧
      trace = .assumptions ⟨assms.box, term, tree.ends.lhs, iffp⟩ tree ∧ trace.forced = [] := by
  cases found : assms.database.tryEquiv term iffp with
  | none => simp [Assumptions.trace, found] at built
  | some tree =>
    simp [Assumptions.trace, found] at built
    subst trace
    exact ⟨tree, rfl, tryEquiv_rhs found, rfl, rfl⟩

theorem assumption_trace_witness {ctx : Context} (live : Level6.SourceContext ctx)
    {assms : Assumptions} {term : Term} {iffp : Bool} {trace : Trace}
    (built : assms.trace term iffp = some trace) (guard : trace.guard ctx = true) :
    ∃ proof, trace.compile ctx [] = some proof ∧ Level1.level.Accepts ctx proof trace.formula := by
  obtain ⟨tree, _, _, rfl, _⟩ := assumption_trace_spec built
  exact Trace.compile_accepted guard
    ⟨live.arities.equalArity, live.arities.iffArity, live.arities.ifArity, live.arities.notArity⟩
    (Level8.assumptions_facts_of_guard live guard) (by simp) (by simp [Trace.forced])

end Silmaril.Milawa.ClauseRewrite.Live.Proofs
