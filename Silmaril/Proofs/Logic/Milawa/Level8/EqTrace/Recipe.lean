module

public import Silmaril.Logic.Milawa.Level8.EqTrace.Recipe
public import Silmaril.Logic.Milawa.Level8.Inference.Thms
import all Silmaril.Logic.Milawa.Level8.EqTrace.Recipe
import all Silmaril.Logic.Milawa.Level8.Inference.Defs

public section

namespace Silmaril.Milawa.Level8.EqTrace.Proofs

open Level1 (Appeal)
open Inference

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

-- These primitive rule checks are useful here even where Inference.Thms
-- only exports the derived common-disjunct eliminator.
private theorem asSyntax {ctx : Context} {f : Formula}
    (formed : f.wellFormed ctx.hasArity = true) :
    f.wellFormed (fun _ _ => true) = true := by
  induction f with
  | pequal lhs rhs =>
    simp only [Formula.wellFormed, Bool.and_eq_true] at formed ⊢
    exact ⟨term_syntax_of_atbl formed.1, term_syntax_of_atbl formed.2⟩
  | pnot arg ih => exact ih formed
  | por lhs rhs ihL ihR =>
    simp only [Formula.wellFormed, Bool.and_eq_true] at formed ⊢
    exact ⟨ihL formed.1, ihR formed.2⟩

private theorem formedOf {ctx : Context} {f : Formula} {p : Appeal}
    (accepted : Level1.level.Accepts ctx p f) : f.wellFormed ctx.hasArity = true :=
  Level1.derives_wellFormed (Level1.level_contract accepted)

private theorem expansion {ctx : Context} {a b : Formula} {p : Appeal}
    (wf : a.wellFormed ctx.hasArity = true) (hp : Level1.level.Accepts ctx p b) :
    Level1.level.Accepts ctx (expand a p) (a ⋎ b) := by
  simpa [under, addHypbox] using add_hypbox (some a) (by simpa using wf) hp

private theorem association {ctx : Context} {a b c : Formula} {p : Appeal}
    (hp : Level1.level.Accepts ctx p (a ⋎ b ⋎ c)) :
    Level1.level.Accepts ctx (assoc a b c p) ((a ⋎ b) ⋎ c) := by
  have wf := asSyntax (formedOf hp)
  simp only [Formula.wellFormed, Bool.and_eq_true] at wf
  obtain ⟨checked, root⟩ := Level1.accepts_iff.mp hp
  apply Level1.accepts_iff.mpr
  simp only [assoc, node, Appeal.checkTree, Appeal.checkForest, List.map_cons, List.map_nil]
  rw [root]
  simp [Appeal.claim, Level1.step, checked, Formula.syntaxOk, Formula.wellFormed, wf.1, wf.2.1, wf.2.2]

private theorem cutAccepted {ctx : Context} {a b c : Formula} {p q : Appeal}
    (hp : Level1.level.Accepts ctx p (a ⋎ b))
    (hq : Level1.level.Accepts ctx q (∼a ⋎ c)) :
    Level1.level.Accepts ctx (cut b c p q) (b ⋎ c) := by
  have wb := (Bool.and_eq_true_iff.mp (asSyntax (formedOf hp))).2
  have wc := (Bool.and_eq_true_iff.mp (asSyntax (formedOf hq))).2
  obtain ⟨pOk, pRoot⟩ := Level1.accepts_iff.mp hp
  obtain ⟨qOk, qRoot⟩ := Level1.accepts_iff.mp hq
  apply Level1.accepts_iff.mpr
  simp only [cut, node, Appeal.checkTree, Appeal.checkForest, List.map_cons, List.map_nil]
  rw [pRoot, qRoot]
  simp [Level1.step, Appeal.claim, pOk, qOk, Formula.syntaxOk, Formula.wellFormed, wb, wc]

theorem recipe_accepted {ctx : Context} {f : Formula} (recipe : Recipe f)
    (h : recipe.inputsOk ctx = true) : Level1.level.Accepts ctx recipe.appeal f := by
  induction recipe with
  | axiomLeaf f =>
    simp only [Recipe.inputsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Level1.accepts_iff.mpr (by
      simp [Recipe.appeal, node, Appeal.claim, Appeal.checkTree, Appeal.checkForest, Level1.step,
        h.1, h.2, Formula.syntaxOk, asSyntax h.2])
  | theoremLeaf f =>
    simp only [Recipe.inputsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact checked_theorem h.1 h.2
  | inst sigma p ih =>
    simp only [Recipe.inputsOk, Bool.and_eq_true] at h
    obtain ⟨checked, root⟩ := Level1.accepts_iff.mp (ih h.2)
    apply Level1.accepts_iff.mpr
    simp only [Recipe.appeal, instantiate, Appeal.checkTree, Appeal.checkForest, List.map_cons,
      List.map_nil]
    rw [root]
    simp [Level1.step, Appeal.claim, checked, h.1.1, h.1.2, Formula.syntaxOk, asSyntax h.1.2]
  | excludedMiddle f =>
    simp only [Recipe.inputsOk] at h
    apply Level1.accepts_iff.mpr
    simp [Recipe.appeal, node, Appeal.claim, Appeal.checkTree, Appeal.checkForest, Level1.step,
      Formula.syntaxOk, Formula.wellFormed, h, asSyntax h]
  | expand a p ih =>
    simp only [Recipe.inputsOk, Bool.and_eq_true] at h
    exact expansion h.1 (ih h.2)
  | expandRight b p ih =>
    simp only [Recipe.inputsOk, Bool.and_eq_true] at h
    have hp := ih h.2
    simpa [Recipe.appeal, Inference.expandRight, (Level1.accepts_iff.mp hp).2] using
      commutativity (expansion h.1 hp)
  | commute p ih => exact commutativity (ih h)
  | associate p ih => exact association (ih h)
  | cut p q ihp ihq =>
    simp only [Recipe.inputsOk, Bool.and_eq_true] at h
    exact cutAccepted (ihp h.1) (ihq h.2)
  | consume common a b negated p q ihp ihq =>
    simp only [Recipe.inputsOk, Bool.and_eq_true] at h
    exact consume_checked common a b negated (ihp h.1) (ihq h.2)
  | binaryCongruence name a b x y =>
    simp only [Recipe.inputsOk] at h
    have formed := asSyntax h
    apply Level1.accepts_iff.mpr
    simp [Recipe.appeal, node, Appeal.claim, Appeal.checkTree, Appeal.checkForest, Level1.step,
      h, Formula.syntaxOk, formed]
    simp [binaryCongruenceFormula, Level1.functionalEqualityOk, binary, Arguments.toList]
  | baseEqual a b =>
    exact base_eval (by simpa [termAtbl, binary, Term.wellFormed, Arguments.length,
      Arguments.wellFormed, functionName, Recipe.inputsOk] using h) rfl

end Silmaril.Milawa.Level8.EqTrace.Proofs
