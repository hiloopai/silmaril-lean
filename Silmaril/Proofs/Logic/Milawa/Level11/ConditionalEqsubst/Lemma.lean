module

public import Silmaril.Logic.Milawa.Level11.ConditionalEqsubst.Witness
public import Silmaril.Proofs.Logic.Milawa.Level11.Fertilize.ClauseTransport

@[expose] public section

namespace Silmaril.Milawa.Level11.ConditionalEqsubst.Proofs

open Fertilize.Proofs (lit sigma1 sigma2 instanceProof theoremLeaf varTerm)

local infix:60 " =ᶠ " => ArityFormula.eq
local prefix:75 "¬ᶠ" => ArityFormula.neg
local infixr:55 " ∨ᶠ " => ArityFormula.disj

variable {ctx : Context}

theorem obligations_iff : sourceObligationsOk ctx = true ↔ SourceObligations ctx := by
  simp only [sourceObligationsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.axioms, h.theorems⟩⟩

theorem environment_of_ok (ok : builderOk ctx = true) : Environment ctx := by
  simp only [builderOk, Bool.and_eq_true, obligations_iff] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2⟩

theorem transportFacts (env : Environment ctx) : Fertilize.TransportFacts ctx :=
  ⟨env.obligations.axioms _ (by simp [sourceAxioms]),
    env.obligations.theorems _ (by simp [sourceTheorems]),
    env.obligations.theorems _ (by simp [sourceTheorems]),
    env.obligations.theorems _ (by simp [sourceTheorems])⟩

def equalCall (env : Environment ctx) (a b : ArityTerm ctx) : ArityTerm ctx :=
  .call2 "EQUAL" rfl env.equalArity a b

def notCall (env : Environment ctx) (a : ArityTerm ctx) : ArityTerm ctx :=
  .call1 "NOT" rfl env.notArity a

def equalCases (env : Environment ctx) (a b : ArityTerm ctx) :
    Proof ((equalCall env a b =ᶠ Bridge.n) ∨ᶠ (equalCall env a b =ᶠ Bridge.t)) :=
  let e := equalCall env (varTerm "X" rfl) (varTerm "Y" rfl)
  let f := (e =ᶠ Bridge.n) ∨ᶠ (e =ᶠ Bridge.t)
  let base := theoremLeaf f (env.obligations.theorems _ (by
    change equalNilOrTrue (.var "X") (.var "Y") ∈ sourceTheorems
    simp [sourceTheorems]))
  instanceProof base [("X", a.val), ("Y", b.val)] (sigma2 a b) _ rfl

def equalWhenDiff (env : Environment ctx) (a b : ArityTerm ctx) :
    Proof ((a =ᶠ b) ∨ᶠ (equalCall env a b =ᶠ Bridge.n)) :=
  let x := varTerm (ctx := ctx) "X" rfl
  let y := varTerm (ctx := ctx) "Y" rfl
  let f := (x =ᶠ y) ∨ᶠ (equalCall env x y =ᶠ Bridge.n)
  have mem : f.val ∈ ctx.axioms := env.obligations.axioms _ (by
    change Bridge.Source.equalWhenDiff.formula ∈ sourceAxioms
    simp [sourceAxioms])
  let base := CheckedAppeal.leaf .axiom f.val (by
    simp [Level1.step, formulaSyntax_of_arity f.property, f.property, mem])
  instanceProof base [("X", a.val), ("Y", b.val)] (sigma2 a b) _ rfl

def notTrueOrNotNil (env : Environment ctx) (a : ArityTerm ctx) :
    Proof (¬ᶠ(a =ᶠ Bridge.t) ∨ᶠ lit a) :=
  let x := varTerm (ctx := ctx) "X" rfl
  let f := ¬ᶠ(x =ᶠ Bridge.t) ∨ᶠ lit x
  let base := theoremLeaf f (env.obligations.theorems _ (by
    change Bridge.Source.notTrueOrNotNil.formula ∈ sourceTheorems
    simp [sourceTheorems]))
  instanceProof base [("X", a.val)] (sigma1 a) _ rfl

def notWhenNotNil (env : Environment ctx) (a : ArityTerm ctx) :
    Proof ((a =ᶠ Bridge.n) ∨ᶠ (notCall env a =ᶠ Bridge.n)) :=
  let x := varTerm (ctx := ctx) "X" rfl
  let f := (x =ᶠ Bridge.n) ∨ᶠ (notCall env x =ᶠ Bridge.n)
  let base := theoremLeaf f (env.obligations.theorems _ (by
    change Bridge.Source.notWhenNotNil.formula ∈ sourceTheorems
    simp [sourceTheorems]))
  instanceProof base [("X", a.val)] (sigma1 a) _ rfl

/-- The source `tactic.conditional-eqsubst-lemma1` converts the first clause
to the disjoined meta-equality consumed by congruence. -/
def correctnessProof (env : Environment ctx) (hyp a b : ArityTerm ctx)
    (input : Proof (lit (notCall env hyp) ∨ᶠ lit (equalCall env a b))) :
    Proof ((hyp =ᶠ Bridge.n) ∨ᶠ (a =ᶠ b)) :=
  let negHyp := lit (notCall env hyp)
  let equalTrue := Proof.disjoinedMpNot input (Proof.expand negHyp (equalCases env a b))
  let equalNonNil := Proof.disjoinedMp equalTrue (Proof.expand negHyp (notTrueOrNotNil env (equalCall env a b)))
  let equality := Proof.disjoinedMpNot equalNonNil (Proof.expand negHyp (Proof.commute (equalWhenDiff env a b)))
  let hypNil := Proof.disjoinedMpNot (Proof.commute equality)
    (Proof.expand (a =ᶠ b) (Proof.commute (notWhenNotNil env hyp)))
  Proof.commute hypNil

end Silmaril.Milawa.Level11.ConditionalEqsubst.Proofs
