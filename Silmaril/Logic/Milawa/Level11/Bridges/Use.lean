module

public import Silmaril.Logic.Milawa.Level11.Bridges.Defs

/-! The source formula compiler and USE literal removal, with checked Level 1 appeals. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Bridge

local infix:60 " =ᶠ " => ArityFormula.eq
local prefix:75 "¬ᶠ" => ArityFormula.neg
local infixr:55 " ∨ᶠ " => ArityFormula.disj

variable {ctx : Context}

def trueImpliesNonNil (ok : Source.notTrueOrNotNil.ok ctx = true) (a : ArityTerm ctx) :
    Proof (¬ᶠ(a =ᶠ t) ∨ᶠ ¬ᶠ(a =ᶠ n)) :=
  Source.notTrueOrNotNil.inst1 ok a _ rfl

def commuteEqual {p : ArityFormula ctx} {a b : ArityTerm ctx}
    (ok : Source.pequalCommutes.ok ctx = true) (proof : Proof (p ∨ᶠ (a =ᶠ b))) :
    Proof (p ∨ᶠ (b =ᶠ a)) :=
  Proof.disjoinedMp proof (Proof.expand p (Source.pequalCommutes.inst2 ok a b _ rfl))

def transEqual {p : ArityFormula ctx} {a b c : ArityTerm ctx}
    (ok : Source.pequalTransitive.ok ctx = true) (left : Proof (p ∨ᶠ (a =ᶠ b)))
    (right : Proof (p ∨ᶠ (b =ᶠ c))) : Proof (p ∨ᶠ (a =ᶠ c)) :=
  let trans := Source.pequalTransitive.inst3 ok a b c
    (¬ᶠ(a =ᶠ b) ∨ᶠ ¬ᶠ(b =ᶠ c) ∨ᶠ (a =ᶠ c)) rfl
  Proof.disjoinedMp right (Proof.disjoinedMp left (Proof.expand p trans))

def disjoinedIfNil (env : UseEnv ctx) {p : ArityFormula ctx} {a : ArityTerm ctx}
    (y z : ArityTerm ctx) (proof : Proof (p ∨ᶠ (a =ᶠ n))) :
    Proof (p ∨ᶠ (iteTerm env.toArities a y z =ᶠ z)) :=
  Proof.disjoinedMp proof (Proof.expand p
    (Source.ifWhenNil.inst3 (env.sourceOk .ifWhenNil (by decide)) a y z _ rfl))

def disjoinedIfNotNil (env : UseEnv ctx) {p : ArityFormula ctx} {a : ArityTerm ctx}
    (y z : ArityTerm ctx) (proof : Proof (p ∨ᶠ ¬ᶠ(a =ᶠ n))) :
    Proof (p ∨ᶠ (iteTerm env.toArities a y z =ᶠ y)) :=
  Proof.disjoinedMpNot proof (Proof.expand p
    (Source.ifWhenNotNil.inst3 (env.sourceOk .ifWhenNotNil (by decide)) a y z _ rfl))

def disjoinedIfSame (env : UseEnv ctx) {p : ArityFormula ctx} {y z : ArityTerm ctx}
    (a : ArityTerm ctx) (proof : Proof (p ∨ᶠ (y =ᶠ z))) :
    Proof (p ∨ᶠ (iteTerm env.toArities a y z =ᶠ y)) :=
  Proof.disjoinedMp proof (Proof.expand p
    (Source.ifWhenSame.inst3 (env.sourceOk .ifWhenSame (by decide)) a y z _ rfl))

def disjoinedNonNil {p : ArityFormula ctx} {a : ArityTerm ctx}
    (ok : Source.notTrueOrNotNil.ok ctx = true) (proof : Proof (p ∨ᶠ (a =ᶠ t))) :
    Proof (p ∨ᶠ ¬ᶠ(a =ᶠ n)) :=
  Proof.disjoinedMp proof (Proof.expand p (trueImpliesNonNil ok a))

structure CompiledFormula (ctx : Context) (f : ArityFormula ctx) where
  code : ArityTerm ctx
  code_eq : code.val = compileFormula f.val
  whenTrue : Proof (¬ᶠf ∨ᶠ (code =ᶠ t))
  whenFalse : Proof (f ∨ᶠ (code =ᶠ n))

def compileFormulaProofs (env : UseEnv ctx) (f : Formula)
    (wf : f.wellFormed ctx.hasArity = true) : CompiledFormula ctx ⟨f, wf⟩ :=
  match f with
  | .pequal lhs rhs =>
    let wellFormed := Bool.and_eq_true_iff.mp wf
    let a : ArityTerm ctx := ⟨lhs, wellFormed.1⟩
    let b : ArityTerm ctx := ⟨rhs, wellFormed.2⟩
    ⟨eqTerm env.toArities a b, rfl,
      Source.equalWhenSame.inst2 (env.sourceOk .equalWhenSame (by decide)) a b _ rfl,
      Source.equalWhenDiff.inst2 (env.sourceOk .equalWhenDiff (by decide)) a b _ rfl⟩
  | .pnot child =>
    let sub := compileFormulaProofs env child wf
    let code := iteTerm env.toArities sub.code n t
    ⟨code, by simp [code, iteTerm, ArityTerm.call3, compileFormula, ifTerm, sub.code_eq, n, t, ArityTerm.quote, nilTerm, trueTerm],
      Proof.insertNegNeg (disjoinedIfNil env n t sub.whenFalse),
      disjoinedIfNotNil env n t
        (disjoinedNonNil (env.sourceOk .notTrueOrNotNil (by decide)) sub.whenTrue)⟩
  | .por lhs rhs =>
    let wellFormed := Bool.and_eq_true_iff.mp wf
    let left := compileFormulaProofs env lhs wellFormed.1
    let right := compileFormulaProofs env rhs wellFormed.2
    let code := iteTerm env.toArities left.code t right.code
    let leftTrue := disjoinedIfNotNil env t right.code
      (disjoinedNonNil (env.sourceOk .notTrueOrNotNil (by decide)) left.whenTrue)
    let rightTrue := disjoinedIfSame env left.code
      (commuteEqual (env.sourceOk .pequalCommutes (by decide)) right.whenTrue)
    let leftFalse := disjoinedIfNil env t right.code left.whenFalse
    let leftWithContext := Proof.commute
      (Proof.underRight (⟨rhs, wellFormed.2⟩ : ArityFormula ctx) (Proof.commute leftFalse))
    let rightWithContext := Proof.associate
      (Proof.expand (⟨lhs, wellFormed.1⟩ : ArityFormula ctx) right.whenFalse)
    ⟨code, by simp [code, iteTerm, ArityTerm.call3, compileFormula, ifTerm,
        left.code_eq, right.code_eq, t, ArityTerm.quote, trueTerm],
      Proof.mergeImplications leftTrue rightTrue,
      transEqual (env.sourceOk .pequalTransitive (by decide)) leftWithContext rightWithContext⟩

/-- The source USE bridge removes its exact prepended literal using the appeal in extras. -/
def dischargeUse (env : UseEnv ctx) {f goal : ArityFormula ctx} (extras : Proof f)
    (current : CheckedAppeal ctx (.por (literal (unary "NOT" (compileFormula f.val))) goal.val)) :
    Proof goal := by
  let code := compileFormulaProofs env f.val f.property
  let isTrue := Proof.mp extras code.whenTrue
  let nonNil := Proof.mp isTrue (trueImpliesNonNil (env.sourceOk .notTrueOrNotNil (by decide)) code.code)
  let negEq := Proof.mpNot nonNil
    (Source.notWhenNotNil.inst1 (env.sourceOk .notWhenNotNil (by decide)) code.code
      ((code.code =ᶠ n) ∨ᶠ (notTerm env.toArities code.code =ᶠ n)) rfl)
  have currentExact : Proof (¬ᶠ(notTerm env.toArities code.code =ᶠ n) ∨ᶠ goal) := by
    change CheckedAppeal ctx (.por (literal (unary "NOT" code.code.val)) goal.val)
    rw [code.code_eq]
    exact current
  exact Proof.mp negEq currentExact

end Silmaril.Milawa.Level11.Bridge
