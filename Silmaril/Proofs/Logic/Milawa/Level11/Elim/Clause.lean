module

public import Silmaril.Proofs.Logic.Milawa.Level11.Elim.Selection
public import Silmaril.Proofs.Logic.Milawa.Level11.Elim.Instantiation
public import Silmaril.Logic.Milawa.Level11.Fertilize.Transport

public section

namespace Silmaril.Milawa.Level11.Elim.Proofs

variable {ctx : Context}

local infix:60 " =ᶠ " => ArityFormula.eq
local infixr:55 " ∨ᶠ " => ArityFormula.disj

theorem obligations_iff : sourceObligationsOk ctx = true ↔ SourceObligations ctx := by
  simp only [sourceObligationsOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.axioms, h.theorems⟩⟩

private theorem transportFacts (env : Environment ctx) : Fertilize.TransportFacts ctx :=
  ⟨env.obligations.axioms _ (by simp [sourceAxioms]),
    env.obligations.theorems _ (by simp [sourceTheorems]),
    env.obligations.theorems _ (by simp [sourceTheorems]),
    env.obligations.theorems _ (by simp [sourceTheorems])⟩

private def car (env : Environment ctx) (x : ArityTerm ctx) : ArityTerm ctx :=
  .call1 "CAR" rfl env.carArity x

private def cdr (env : Environment ctx) (x : ArityTerm ctx) : ArityTerm ctx :=
  .call1 "CDR" rfl env.cdrArity x

private def consp (env : Environment ctx) (x : ArityTerm ctx) : ArityTerm ctx :=
  .call1 "CONSP" rfl env.conspArity x

private def rebuilt (env : Environment ctx) (x : ArityTerm ctx) : ArityTerm ctx :=
  .call2 "CONS" rfl env.consArity (car env x) (cdr env x)

private def instantiate {f : Formula} (proof : CheckedAppeal ctx f)
    (sigma : Substitution) (ok : substitutionOk sigma = true) (out : ArityFormula ctx)
    (exactFormula : f.substitute sigma = out.val) : Proof out :=
  proof.unary .instantiation _ (.substitution sigma) (by
    simp [Level1.step, formulaSyntax_of_arity out.property, out.property, ok, exactFormula])

/-- The checked instance of the pinned destructor axiom, with its equality reversed. -/
private def destructorEquality (env : Environment ctx) (x : ArityTerm ctx) :
    Proof (((consp env x) =ᶠ Bridge.n) ∨ᶠ (x =ᶠ rebuilt env x)) := by
  let sourceVar : ArityTerm ctx := ⟨.var "X", rfl⟩
  let ax := ((consp env sourceVar) =ᶠ Bridge.n) ∨ᶠ (rebuilt env sourceVar =ᶠ sourceVar)
  have mem : ax.val ∈ ctx.axioms :=
    env.obligations.axioms consOfCarAndCdr (by simp [sourceAxioms])
  let leaf : Proof ax := CheckedAppeal.leaf .axiom ax.val (by
    simp [Level1.step, formulaSyntax_of_arity ax.property, ax.property, mem])
  let swapped := Fertilize.commuteEquality (transportFacts env)
    (rebuilt env sourceVar) sourceVar ((consp env sourceVar) =ᶠ Bridge.n) leaf
  exact instantiate swapped [("X", x.val)]
    (by simp [substitutionOk, variableName, Bridge.boundTermSyntax x]) _ rfl

private def restoreActive (env : Environment ctx) (choice : Selection) (head : Term) (tail : Clause)
    (arity : (head :: tail).all (termAt ctx) = true)
    (valid : variableName choice.name = true ∧ variableName choice.carName = true ∧
      variableName choice.cdrName = true ∧ choice.carName ∉ (head :: tail).flatMap freeVars ∧
      choice.cdrName ∉ (head :: tail).flatMap freeVars ∧ choice.carName ≠ choice.cdrName)
    (input : GoalVector ctx [applicability choice (head :: tail), generalized choice (head :: tail)]) :
    Proof (ArityClause.ofTerms head tail arity).formula := by
  obtain ⟨nameOk, carOk, cdrOk, aFresh, dFresh, distinct⟩ := valid
  let original := ArityClause.ofTerms head tail arity
  have exactTerms : original.terms = head :: tail := ArityClause.ofTerms_eq head tail arity
  let x : ArityTerm ctx := ⟨.var choice.name, by simp [termAt, Term.wellFormed, nameOk]⟩
  let hyp := consp env x
  let p := hyp =ᶠ Bridge.n
  let replacement := rebuilt env x
  let transport := Fertilize.replacementTransport (transportFacts env) x replacement p
    (destructorEquality env x) original
  have appliedClaim : clauseFormula (applicability choice (head :: tail)) =
      some (p.neg.disj original.formula).val := by
    have h := (ArityClause.cons hyp original).formula_eq
    change clauseFormula (unary "CONSP" (.var choice.name) :: original.terms) = _ at h
    simpa only [exactTerms, applicability, ArityClause.formula, Bridge.sign, p, ite_true] using h
  let (applied, generalizedInput) := input.pop appliedClaim
  have specialized := specialization_eq choice (head :: tail) aFresh dFresh distinct
  have generalizedClaim : clauseFormula (generalized choice (head :: tail)) =
      some (Level1.disjoin (literal (replaceTerm (.var choice.name)
        (consTerm (.var choice.carName) (.var choice.cdrName)) head))
        ((generalized choice tail).map literal)) := rfl
  let generalizedProof := GoalVector.singleProof generalizedClaim generalizedInput
  have rhs := transport.changed.formula_eq
  rw [transport.exactTerms, exactTerms] at rhs
  change clauseFormula ((head :: tail).map
    (replaceTerm (.var choice.name) (reassembled (.var choice.name)))) = _ at rhs
  rw [generalizedClaim, Option.map_some, rhs] at specialized
  let specializedProof := instantiate generalizedProof (specializer choice) (by
    have carSyntax := Bridge.boundTermSyntax (car env x)
    have cdrSyntax := Bridge.boundTermSyntax (cdr env x)
    change (unary "CAR" (.var choice.name)).syntaxOk = true at carSyntax
    change (unary "CDR" (.var choice.name)).syntaxOk = true at cdrSyntax
    simp [specializer, substitutionOk, carOk, cdrOk, carSyntax, cdrSyntax])
    transport.changed.formula (Option.some.inj specialized)
  let conditional := Proof.mp specializedProof transport.implication
  exact Proof.contract (Proof.cut conditional applied)

def restoreClause (env : Environment ctx) (names : Names) (namesValid : namesOk names = true)
    (head : Term) (tail : Clause) (arity : (head :: tail).all (termAt ctx) = true)
    (input : GoalVector ctx (clauseGoals names (head :: tail))) :
    Proof (ArityClause.ofTerms head tail arity).formula :=
  match found : select names (head :: tail) with
  | none =>
    GoalVector.singleProof (ArityClause.ofTerms_eq head tail arity ▸
      (ArityClause.ofTerms head tail arity).formula_eq)
      (by simpa only [clauseGoals, found] using input)
  | some choice =>
    restoreActive env choice head tail arity (selection_valid namesValid found)
      (by simpa only [clauseGoals, found] using input)

end Silmaril.Milawa.Level11.Elim.Proofs
