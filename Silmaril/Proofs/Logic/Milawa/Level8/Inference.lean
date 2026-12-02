module

public import Silmaril.Logic.Milawa.Level8.Inference.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs

public section

namespace Silmaril.Milawa.Level8.Inference.Proofs

open Level1 (Appeal Method)

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

mutual

  private theorem term_syntaxOf {arity : String → Nat → Bool} {scope : String → Bool}
      (term : Term) (wf : term.wellFormed arity scope = true) :
      term.wellFormed (fun _ _ => true) scope = true := by
    cases term with
    | var name => exact wf
    | quote => rfl
    | call name args =>
      simp only [Term.wellFormed, Bool.and_eq_true] at wf ⊢
      exact ⟨⟨wf.1.1, True.intro⟩, args_syntaxOf args wf.2⟩
    | lambda formals body args =>
      simp only [Term.wellFormed, Bool.and_eq_true] at wf ⊢
      exact ⟨⟨wf.1.1, term_syntaxOf body wf.1.2⟩, args_syntaxOf args wf.2⟩

  private theorem args_syntaxOf {arity : String → Nat → Bool} {scope : String → Bool}
      (args : Arguments) (wf : args.wellFormed arity scope = true) :
      args.wellFormed (fun _ _ => true) scope = true := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Arguments.wellFormed, Bool.and_eq_true] at wf ⊢
      exact ⟨term_syntaxOf head wf.1, args_syntaxOf tail wf.2⟩
end

theorem term_syntax_of_atbl {ctx : Context} {term : Term}
    (formed : termAtbl ctx term = true) : term.syntaxOk = true :=
  term_syntaxOf term formed

theorem syntaxOf_wellFormed {arity : String → Nat → Bool} {f : Formula}
    (wf : f.wellFormed arity = true) : f.syntaxOk = true := by
  induction f with
  | pequal lhs rhs =>
    simp only [Formula.syntaxOk, Formula.wellFormed, Bool.and_eq_true] at wf ⊢
    exact ⟨term_syntaxOf lhs wf.1, term_syntaxOf rhs wf.2⟩
  | pnot arg ih => exact ih wf
  | por lhs rhs ihL ihR =>
    simp only [Formula.syntaxOk, Formula.wellFormed, Bool.and_eq_true] at wf ⊢
    exact ⟨ihL wf.1, ihR wf.2⟩

theorem wellFormed_of_accepts {ctx : Context} {f : Formula} {proof : Appeal}
    (accepted : Level1.level.Accepts ctx proof f) : f.wellFormed ctx.hasArity = true :=
  Level1.derives_wellFormed (Level1.level_contract accepted)

theorem expansion {ctx : Context} {a b : Formula} {proof : Appeal}
    (added : a.wellFormed ctx.hasArity = true) (given : Level1.level.Accepts ctx proof b) :
    Level1.level.Accepts ctx (expand a proof) (a ⋎ b) := by
  have syntaxA : a.wellFormed (fun _ _ => true) = true := syntaxOf_wellFormed added
  have syntaxB : b.wellFormed (fun _ _ => true) = true := syntaxOf_wellFormed (wellFormed_of_accepts given)
  obtain ⟨checked, root⟩ := Level1.accepts_iff.mp given
  apply Level1.accepts_iff.mpr
  simp only [expand, node, Appeal.checkTree, Appeal.checkForest, List.map_cons, List.map_nil]
  rw [root]
  simp [Appeal.claim, Level1.step, Formula.syntaxOk, Formula.wellFormed, syntaxA, syntaxB,
    added, checked]

theorem associativity {ctx : Context} {a b c : Formula} {proof : Appeal}
    (given : Level1.level.Accepts ctx proof (a ⋎ b ⋎ c)) :
    Level1.level.Accepts ctx (assoc a b c proof) ((a ⋎ b) ⋎ c) := by
  have formed := wellFormed_of_accepts given
  simp only [Formula.wellFormed, Bool.and_eq_true] at formed
  have syntaxA : a.wellFormed (fun _ _ => true) = true := syntaxOf_wellFormed formed.1
  have syntaxB : b.wellFormed (fun _ _ => true) = true := syntaxOf_wellFormed formed.2.1
  have syntaxC : c.wellFormed (fun _ _ => true) = true := syntaxOf_wellFormed formed.2.2
  obtain ⟨checked, root⟩ := Level1.accepts_iff.mp given
  apply Level1.accepts_iff.mpr
  simp only [assoc, node, Appeal.checkTree, Appeal.checkForest, List.map_cons, List.map_nil]
  rw [root]
  simp [Appeal.claim, Level1.step, Formula.syntaxOk, Formula.wellFormed, syntaxA, syntaxB,
    syntaxC, checked]

theorem contraction {ctx : Context} {a : Formula} {proof : Appeal}
    (given : Level1.level.Accepts ctx proof (a ⋎ a)) :
    Level1.level.Accepts ctx (contract a proof) a := by
  have wf := wellFormed_of_accepts given
  have syntaxA : a.wellFormed (fun _ _ => true) = true := syntaxOf_wellFormed (show a.wellFormed ctx.hasArity = true by
    simpa [Formula.wellFormed] using wf)
  obtain ⟨checked, root⟩ := Level1.accepts_iff.mp given
  apply Level1.accepts_iff.mpr
  simp only [contract, node, Appeal.checkTree, Appeal.checkForest, List.map_cons, List.map_nil]
  rw [root]
  simp [Appeal.claim, Level1.step, Formula.syntaxOk, syntaxA, checked]

theorem cut_checked {ctx : Context} {a b c : Formula} {left right : Appeal}
    (hl : Level1.level.Accepts ctx left (a ⋎ b))
    (hr : Level1.level.Accepts ctx right (∼a ⋎ c)) :
    Level1.level.Accepts ctx (cut b c left right) (b ⋎ c) := by
  have wfL := wellFormed_of_accepts hl
  have wfR := wellFormed_of_accepts hr
  simp only [Formula.wellFormed, Bool.and_eq_true] at wfL wfR
  have syntaxB : b.wellFormed (fun _ _ => true) = true := syntaxOf_wellFormed wfL.2
  have syntaxC : c.wellFormed (fun _ _ => true) = true := syntaxOf_wellFormed wfR.2
  obtain ⟨checkedL, rootL⟩ := Level1.accepts_iff.mp hl
  obtain ⟨checkedR, rootR⟩ := Level1.accepts_iff.mp hr
  apply Level1.accepts_iff.mpr
  simp only [cut, node, Appeal.checkTree, Appeal.checkForest, List.map_cons, List.map_nil]
  rw [rootL, rootR]
  simp [Appeal.claim, Level1.step, Formula.syntaxOk, Formula.wellFormed, syntaxB, syntaxC,
    checkedL, checkedR]

theorem schema {ctx : Context} {a : Formula} (wf : a.wellFormed ctx.hasArity = true) :
    Level1.level.Accepts ctx (node .propositionalSchema (∼a ⋎ a)) (∼a ⋎ a) := by
  have syntaxA : a.wellFormed (fun _ _ => true) = true := syntaxOf_wellFormed wf
  apply Level1.accepts_iff.mpr
  simp [node, Appeal.claim, Appeal.checkTree, Appeal.checkForest, Level1.step, Formula.syntaxOk,
    Formula.wellFormed, syntaxA, wf]

theorem commutativity {ctx : Context} {a b : Formula} {proof : Appeal}
    (given : Level1.level.Accepts ctx proof (a ⋎ b)) :
    Level1.level.Accepts ctx (commute a b proof) (b ⋎ a) := by
  have wf := wellFormed_of_accepts given
  simp only [Formula.wellFormed, Bool.and_eq_true] at wf
  exact cut_checked given (schema wf.1)

theorem expansion_right {ctx : Context} {a b : Formula} {proof : Appeal}
    (added : b.wellFormed ctx.hasArity = true) (given : Level1.level.Accepts ctx proof a) :
    Level1.level.Accepts ctx (expandRight b proof) (a ⋎ b) := by
  have root := (Level1.accepts_iff.mp given).2
  unfold expandRight
  rw [root]
  exact commutativity (expansion added given)

theorem checked_theorem {ctx : Context} {schema : Formula}
    (inTable : schema ∈ ctx.theorems) (wf : schema.wellFormed ctx.hasArity = true) :
    Level1.level.Accepts ctx (node .theorem schema) schema := by
  apply Level1.accepts_iff.mpr
  simp [node, Appeal.claim, Appeal.checkTree, Appeal.checkForest, Level1.step, inTable, wf,
    syntaxOf_wellFormed wf]

theorem checked_instantiation {ctx : Context} {schema : Formula} {proof : Appeal}
    (sigma : Substitution) (substOk : substitutionOk sigma = true)
    (formed : (schema.substitute sigma).wellFormed ctx.hasArity = true)
    (given : Level1.level.Accepts ctx proof schema) :
    Level1.level.Accepts ctx (instantiate sigma proof) (schema.substitute sigma) := by
  have syntaxF := syntaxOf_wellFormed formed
  obtain ⟨checked, root⟩ := Level1.accepts_iff.mp given
  apply Level1.accepts_iff.mpr
  simp only [instantiate, Appeal.checkTree, Appeal.checkForest, List.map_cons, List.map_nil]
  rw [root]
  simp [Appeal.claim, Level1.step, substOk, formed, syntaxF, checked]

theorem checked_theoremInstance {ctx : Context} {schema : Formula}
    (inTable : schema ∈ ctx.theorems) (wf : schema.wellFormed ctx.hasArity = true)
    (sigma : Substitution) (substOk : substitutionOk sigma = true)
    (formed : (schema.substitute sigma).wellFormed ctx.hasArity = true) :
    Level1.level.Accepts ctx (theoremInstance schema sigma) (schema.substitute sigma) :=
  checked_instantiation sigma substOk formed (checked_theorem inTable wf)

theorem add_hypbox {ctx : Context} (common : Option Formula) {f : Formula} {proof : Appeal}
    (formed : ∀ p ∈ common.toList, p.wellFormed ctx.hasArity = true)
    (given : Level1.level.Accepts ctx proof f) :
    Level1.level.Accepts ctx (addHypbox common proof) (under common f) := by
  cases common with
  | none => exact given
  | some p => exact expansion (formed p (by simp)) given

theorem consume_checked {ctx : Context} (common : Option Formula) (a b : Formula)
    (negated : Bool) {fact implication : Appeal}
    (hf : Level1.level.Accepts ctx fact (under common (if negated then ∼a else a)))
    (hi : Level1.level.Accepts ctx implication (under common ((if negated then a else ∼a) ⋎ b))) :
    Level1.level.Accepts ctx (consume common a b negated fact implication) (under common b) := by
  cases common with
  | none =>
    have wf := wellFormed_of_accepts hi
    have wb : b.wellFormed ctx.hasArity = true := (Bool.and_eq_true_iff.mp wf).2
    cases negated with
    | false => exact contraction (cut_checked (expansion_right wb hf) hi)
    | true => exact contraction (cut_checked hi (expansion_right wb hf))
  | some p =>
    let premise := if negated then ∼a else a
    let condition := if negated then a else ∼a
    change Level1.level.Accepts ctx fact (p ⋎ premise) at hf
    change Level1.level.Accepts ctx implication (p ⋎ condition ⋎ b) at hi
    have wf := wellFormed_of_accepts hi
    simp only [Formula.wellFormed, Bool.and_eq_true] at wf
    have factReady := commutativity (associativity (expansion wf.2.2 hf))
    have impReordered := commutativity (associativity hi)
    have implicationReady := commutativity (associativity impReordered)
    cases negated with
    | false => exact commutativity (contraction (cut_checked factReady implicationReady))
    | true => exact commutativity (contraction (cut_checked implicationReady factReady))

theorem base_eval {ctx : Context} {name : String} {args : Arguments} {result : Object}
    (wf : termAtbl ctx (.call name args) = true)
    (evaluated : (args.quoted >>= Level1.baseEval name) = some result) :
    Level1.level.Accepts ctx (node .baseEval (.pequal (.call name args) (.quote result)))
      (.pequal (.call name args) (.quote result)) := by
  have wfFormula : (Formula.pequal (.call name args) (.quote result)).wellFormed ctx.hasArity = true :=
    Bool.and_eq_true_iff.mpr ⟨wf, rfl⟩
  apply Level1.accepts_iff.mpr
  simp [node, Appeal.claim, Appeal.checkTree, Appeal.checkForest, Level1.step, syntaxOf_wellFormed wfFormula,
    show (Term.call name args).wellFormed ctx.hasArity (fun _ => true) = true from wf, evaluated]

theorem not_t_from_nil {ctx : Context} {term : Term} {proof : Appeal}
    (formed : termAtbl ctx term = true) (fact : notTOrNotNil ∈ ctx.theorems)
    (given : Level1.level.Accepts ctx proof (.pequal term nilTerm)) :
    Level1.level.Accepts ctx (notTFromNil term proof) (∼(.pequal term truthTerm)) := by
  let sigma : Substitution := [("X", term)]
  have substOK : substitutionOk sigma = true := by
    simp [sigma, substitutionOk, variableName, term_syntax_of_atbl formed]
  have schemaOk : notTOrNotNil.wellFormed ctx.hasArity = true := rfl
  have eq : notTOrNotNil.substitute sigma = (∼(.pequal term truthTerm) ⋎ literal term) := rfl
  have wf : (notTOrNotNil.substitute sigma).wellFormed ctx.hasArity = true := by
    rw [eq]
    simp [literal, Formula.wellFormed, nilTerm, truthTerm, Term.wellFormed,
      show term.wellFormed ctx.hasArity (fun _ => true) = true from formed]
  have h := checked_theoremInstance fact schemaOk sigma substOK wf
  rw [eq] at h
  exact consume_checked none (.pequal term nilTerm) (∼(.pequal term truthTerm))
    false given (commutativity h)

end Silmaril.Milawa.Level8.Inference.Proofs
