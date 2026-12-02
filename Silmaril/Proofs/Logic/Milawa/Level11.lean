module

public import Silmaril.Logic.Milawa.Level11.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level11.Checked.Thms

public section

namespace Silmaril.Milawa.Level11.Proofs

mutual
  theorem replace_undo (term expr : Term) (name : String)
      (fresh : occursFree name term = false) :
      (replaceTerm expr (.var name) term).substitute [(name, expr)] = term := by
    by_cases same : term = expr
    · subst expr
      rw [replaceTerm.eq_def]
      simp [Term.substitute, List.lookup]
    · cases term with
      | var v =>
        have distinct : (v == name) = false := fresh
        simp [replaceTerm, Term.substitute, List.lookup, same, distinct]
      | quote value => simp [replaceTerm, Term.substitute, same]
      | call fn args =>
        simp only [replaceTerm, same, ite_false, Term.substitute]
        rw [replaceArgs_undo args expr name fresh]
      | lambda formals body actuals =>
        simp only [replaceTerm, same, ite_false, Term.substitute]
        rw [replaceArgs_undo actuals expr name fresh]

  theorem replaceArgs_undo (args : Arguments) (expr : Term) (name : String)
      (fresh : occursFreeInArgs name args = false) :
      (replaceArgs expr (.var name) args).substitute [(name, expr)] = args := by
    cases args with
    | nil => rfl
    | cons term tail =>
      simp only [occursFreeInArgs, Bool.or_eq_false_iff] at fresh
      simp only [replaceArgs, Arguments.substitute]
      rw [replace_undo term expr name fresh.1, replaceArgs_undo tail expr name fresh.2]
end

private theorem disjoin_restore (head : Term) (tail : Clause) (expr : Term) (name : String)
    (fresh : (head :: tail).any (occursFree name) = false) :
    (Level1.disjoin (literal (replaceTerm expr (.var name) head))
      ((tail.map (replaceTerm expr (.var name))).map literal)).substitute [(name, expr)] =
      Level1.disjoin (literal head) (tail.map literal) := by
  simp only [List.any_cons, Bool.or_eq_false_iff] at fresh
  have headRestored : (literal (replaceTerm expr (.var name) head)).substitute [(name, expr)] =
      literal head := by
    simp [literal, Formula.substitute, Term.substitute, replace_undo head expr name fresh.1]
  cases tail with
  | nil => exact headRestored
  | cons next rest =>
    simp only [List.map_cons, Level1.disjoin, Formula.substitute, headRestored]
    rw [disjoin_restore next rest expr name fresh.2]


theorem generalizeClause_derives {ctx : Context} {head expr : Term} {tail : Clause} {name : String}
    (fresh : (head :: tail).any (occursFree name) = false)
    (validName : variableName name = true) (validExpr : expr.syntaxOk = true)
    (wellFormed : (Level1.disjoin (literal head) (tail.map literal)).wellFormed ctx.hasArity = true)
    (proof : Level1.Derives ctx
      (Level1.disjoin (literal (replaceTerm expr (.var name) head))
        ((tail.map (replaceTerm expr (.var name))).map literal))) :
    Level1.Derives ctx (Level1.disjoin (literal head) (tail.map literal)) := by
  have syntaxOk := formulaSyntax_of_arity wellFormed
  let premise :=
    Level1.disjoin (literal (replaceTerm expr (.var name) head))
      ((tail.map (replaceTerm expr (.var name))).map literal)
  apply Level1.Derives.step (method := .instantiation)
    (extras := .substitution [(name, expr)]) (premises := [premise])
  · simp [-List.map_map, Level1.step, syntaxOk, wellFormed, substitutionOk, validName, validExpr,
      premise, disjoin_restore head tail expr name fresh]
  · intro f member
    simp only [List.mem_singleton] at member
    subst f
    exact proof

private theorem checkedForest_member {ctx : Context} {proof : Level1.Appeal}
    {proofs : List Level1.Appeal} (checked : Level1.Appeal.checkForest ctx proofs = true)
    (member : proof ∈ proofs) : proof.checkTree ctx = true := by
  induction proofs with
  | nil => cases member
  | cons head tail ih =>
    have checks := Bool.and_eq_true_iff.mp checked
    rcases List.mem_cons.mp member with eq | inTail
    · exact eq ▸ checks.1
    · exact ih checks.2 inTail

theorem compileCore_checked {ctx : Context} {env : Option (Induct.FormulaEnvironment ctx)}
    {input : Input} {proof : Level1.Appeal}
    (compiled : compileCore ctx env input = some proof) :
    input.sourceOk ctx = true ∧ Level1.level.Accepts ctx proof input.claim := by
  by_cases source : input.sourceOk ctx = true
  · refine ⟨source, Level1.accepts_iff.mpr ?_⟩
    cases history : input.skeleton.compileHistory ctx env input.children with
    | none => simp [compileCore, source, history] at compiled
    | some original =>
      by_cases checked : Level1.Appeal.checkForest ctx original = true
      · have selected : original.find? (fun p => p.claim == input.claim) = some proof := by
          simp [compileCore, source, history, checked] at compiled
          exact compiled.2
        have exactClaim := List.find?_some selected
        exact ⟨checkedForest_member checked (List.mem_of_find?_eq_some selected), beq_iff_eq.mp exactClaim⟩
      · simp [compileCore, source, history, checked] at compiled
  · simp [compileCore, source] at compiled

theorem compile_checked {ctx : Context} {input : Input} {proof : Level1.Appeal}
    (compiled : compile ctx input = some proof) :
    input.sourceOk ctx = true ∧ Level1.level.Accepts ctx proof input.claim :=
  compileCore_checked compiled

def level_refines : level.Refines Level1.level where
  reduce := compile
  preserves := by
    intro ctx input conclusion accepts
    change (compile ctx input).map (fun _ => input.claim) = some conclusion at accepts
    cases compiled : compile ctx input with
    | none => simp [compiled] at accepts
    | some proof =>
      simp only [compiled, Option.map_some, Option.some.injEq] at accepts
      subst conclusion
      exact ⟨proof, rfl, (compile_checked compiled).2⟩

end Silmaril.Milawa.Level11.Proofs
