module

public import Silmaril.Logic.Milawa.Level11.Checked.Thms

/-! Level 1 proof constructors for the propositional steps used by the tactic bridges. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Proof

local prefix:75 "¬ᶠ" => ArityFormula.neg
local infixr:55 " ∨ᶠ " => ArityFormula.disj

variable {ctx : Context}

def schema (a : ArityFormula ctx) : Proof (¬ᶠa ∨ᶠ a) :=
  CheckedAppeal.leaf .propositionalSchema _ (by
    simp [Level1.step, ArityFormula.neg, ArityFormula.disj,
      (show Formula.wellFormed (fun _ _ => true) a.val = true from formulaSyntax_of_arity a.property), a.property, Formula.syntaxOk, Formula.wellFormed])

def expand (a : ArityFormula ctx) {b : ArityFormula ctx} (proof : Proof b) :
    Proof (a ∨ᶠ b) :=
  proof.unary .expansion _ .none (by
    simp [Level1.step, ArityFormula.disj, (show Formula.wellFormed (fun _ _ => true) a.val = true from formulaSyntax_of_arity a.property),
      (show Formula.wellFormed (fun _ _ => true) b.val = true from formulaSyntax_of_arity b.property), Formula.syntaxOk, Formula.wellFormed, a.property])

def cut {a b c : ArityFormula ctx} (left : Proof (a ∨ᶠ b))
    (right : Proof (¬ᶠa ∨ᶠ c)) : Proof (b ∨ᶠ c) :=
  left.binary right .cut _ (by
    simp [Level1.step, ArityFormula.neg, ArityFormula.disj, Formula.syntaxOk,
      Formula.wellFormed, (show Formula.wellFormed (fun _ _ => true) b.val = true from formulaSyntax_of_arity b.property), (show Formula.wellFormed (fun _ _ => true) c.val = true from formulaSyntax_of_arity c.property)])

def associate {a b c : ArityFormula ctx} (proof : Proof (a ∨ᶠ b ∨ᶠ c)) :
    Proof ((a ∨ᶠ b) ∨ᶠ c) :=
  proof.unary .associativity _ .none (by
    simp [Level1.step, ArityFormula.disj, Formula.syntaxOk, Formula.wellFormed,
      (show Formula.wellFormed (fun _ _ => true) a.val = true from formulaSyntax_of_arity a.property), (show Formula.wellFormed (fun _ _ => true) b.val = true from formulaSyntax_of_arity b.property),
      (show Formula.wellFormed (fun _ _ => true) c.val = true from formulaSyntax_of_arity c.property)])

def contract {a : ArityFormula ctx} (proof : Proof (a ∨ᶠ a)) : Proof a :=
  proof.unary .contraction _ .none (by simp [Level1.step, ArityFormula.disj, formulaSyntax_of_arity a.property])

def commute {a b : ArityFormula ctx} (proof : Proof (a ∨ᶠ b)) : Proof (b ∨ᶠ a) :=
  cut proof (schema a)

def rightExpand (b : ArityFormula ctx) {a : ArityFormula ctx} (proof : Proof a) :
    Proof (a ∨ᶠ b) :=
  commute (expand b proof)

def mp {a b : ArityFormula ctx} (proof : Proof a) (implication : Proof (¬ᶠa ∨ᶠ b)) :
    Proof b :=
  contract (cut (rightExpand b proof) implication)

def mpNot {a b : ArityFormula ctx} (proof : Proof (¬ᶠa)) (implication : Proof (a ∨ᶠ b)) :
    Proof b :=
  contract (cut implication (rightExpand b proof))

def implyTrans {a b c : ArityFormula ctx} (left : Proof (¬ᶠa ∨ᶠ b))
    (right : Proof (¬ᶠb ∨ᶠ c)) : Proof (¬ᶠa ∨ᶠ c) :=
  cut (commute left) right

def insertNegNeg {a b : ArityFormula ctx} (proof : Proof (a ∨ᶠ b)) :
    Proof (¬ᶠ(¬ᶠa) ∨ᶠ b) :=
  commute (cut proof (commute (schema (¬ᶠa))))

def contrapose {a b : ArityFormula ctx} (proof : Proof (¬ᶠa ∨ᶠ b)) :
    Proof (¬ᶠ(¬ᶠb) ∨ᶠ ¬ᶠa) :=
  insertNegNeg (commute proof)

def underLeft {p a : ArityFormula ctx} (b : ArityFormula ctx) (proof : Proof (p ∨ᶠ a)) :
    Proof (p ∨ᶠ b ∨ᶠ a) :=
  commute (associate (expand b (commute proof)))

def underRight {p a : ArityFormula ctx} (b : ArityFormula ctx) (proof : Proof (p ∨ᶠ a)) :
    Proof (p ∨ᶠ a ∨ᶠ b) :=
  commute (associate (commute (associate (expand b proof))))

def disjoinedContract {p a : ArityFormula ctx} (proof : Proof (p ∨ᶠ a ∨ᶠ a)) :
    Proof (p ∨ᶠ a) :=
  contract (associate (expand p (commute (associate proof))))

def disjoinedMp {p a b : ArityFormula ctx} (proof : Proof (p ∨ᶠ a))
    (implication : Proof (p ∨ᶠ ¬ᶠa ∨ᶠ b)) : Proof (p ∨ᶠ b) :=
  let positive := commute (associate (expand b proof))
  let negative := commute (associate (commute (associate implication)))
  commute (contract (cut positive negative))

def disjoinedMpNot {p a b : ArityFormula ctx} (proof : Proof (p ∨ᶠ ¬ᶠa))
    (implication : Proof (p ∨ᶠ a ∨ᶠ b)) : Proof (p ∨ᶠ b) :=
  let positive := commute (associate (commute (associate implication)))
  let negative := commute (associate (expand b proof))
  commute (contract (cut positive negative))

def mergeImplications {a b c : ArityFormula ctx}
    (left : Proof (¬ᶠa ∨ᶠ c)) (right : Proof (¬ᶠb ∨ᶠ c)) : Proof (¬ᶠ(a ∨ᶠ b) ∨ᶠ c) :=
  let exposedB := commute (associate (schema (a ∨ᶠ b)))
  let replacedB := cut exposedB right
  let exposedA := commute (associate (commute replacedB))
  let replacedA := cut exposedA left
  disjoinedContract (commute (associate (commute replacedA)))

end Silmaril.Milawa.Level11.Proof
