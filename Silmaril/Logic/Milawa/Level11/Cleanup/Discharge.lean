module

public import Silmaril.Logic.Milawa.Level11.Cleanup.Clause
public import Silmaril.Logic.Milawa.Level11.Cleanup.Guard.Defs

@[expose] public section

namespace Silmaril.Milawa.Level11

local infix:60 " =ᶠ " => ArityFormula.eq
local prefix:75 "¬ᶠ" => ArityFormula.neg
local infixr:55 " ∨ᶠ " => ArityFormula.disj

variable {ctx : Context}

namespace Bridge

def quotedNonNil (env : CleanupEnv ctx) (value : Object) (distinct : value ≠ .nil) :
    Proof (sign true (.quote ctx value)) := by
  let q := ArityTerm.quote ctx value
  let e := eqTerm env.toArities q n
  let test : Proof (e =ᶠ n) := CheckedAppeal.leaf .baseEval _ (by
    change Level1.step ctx .baseEval (.pequal (call2 "EQUAL" (.quote value) nilTerm) nilTerm)
      [] .none = true
    have diff : (value == Object.nil) = false := by simpa using distinct
    simp [Level1.step, call2, Formula.syntaxOk, Formula.wellFormed,
      Term.wellFormed, Arguments.wellFormed, Arguments.length, nilTerm,
      env.toArities.equalArity, functionName, Arguments.quoted, Level1.baseEval, diff, Object.bool])
  let possible := trueImpliesNonNil (env.sourceOk .notTrueOrNotNil (by decide)) e
  let notTrue := Proof.mp test (Proof.commute possible)
  let result := Source.equalWhenSame.inst2 (env.sourceOk .equalWhenSame (by decide)) q n
    (sign true q ∨ᶠ (e =ᶠ t)) rfl
  exact Proof.mpNot notTrue (Proof.commute result)

def obviousProof (env : CleanupEnv ctx) (term : Term) (wf : termAt ctx term = true)
    (ok : obvious term = true) : Proof (sign true ⟨term, wf⟩) := by
  cases term with
  | quote value => exact quotedNonNil env value (by simpa [obvious] using ok)
  | var _ | lambda _ _ _ => simp [obvious] at ok
  | call fn args =>
    have form : Term.call fn args = unary "NOT" nilTerm := by
      unfold obvious at ok
      split at ok
      · contradiction
      · assumption
      · contradiction
    have proved := Proof.mp
      (Source.reflexivity.inst1 (env.sourceOk .reflexivity (by decide)) n (n =ᶠ n) rfl)
      (notFromNil env n)
    change CheckedAppeal ctx (literal (.call fn args))
    rw [form]
    exact proved

structure Complement (ctx : Context) (a : ArityTerm ctx) where
  other : ArityTerm ctx
  other_eq : other.val = complement a.val
  disjunction : Proof (sign true a ∨ᶠ sign true other)

def complementProof (env : CleanupEnv ctx) (term : Term) (wf : termAt ctx term = true) :
    Complement ctx ⟨term, wf⟩ := by
  cases found : simpleNegativeGuts term with
  | none =>
    exact ⟨notTerm env.toArities ⟨term, wf⟩,
      by simp [complement, found, notTerm, ArityTerm.call1, unary], notFromNil env ⟨term, wf⟩⟩
  | some guts =>
    have form : term = unary "NOT" guts := by
      unfold simpleNegativeGuts at found
      split at found
      · simp [unary, Option.some.inj found]
      · contradiction
    subst term
    let a : ArityTerm ctx := ⟨guts, negativeGuts_arity .not wf⟩
    exact ⟨a, rfl, Proof.commute (notFromNil env a)⟩

end Bridge

namespace ArityClause

def proveObvious (env : Bridge.CleanupEnv ctx) (clause : ArityClause ctx)
    (found : clause.terms.any obvious = true) : Proof clause.formula :=
  match clause with
  | .single term => Bridge.obviousProof env term.val term.property (by simpa [terms] using found)
  | .cons head tail =>
    if first : obvious head.val = true then
      Proof.rightExpand tail.formula (Bridge.obviousProof env head.val head.property first)
    else
      Proof.expand (Bridge.sign true head) (proveObvious env tail (by
        simpa [terms, first] using found))

def proveComplement (env : Bridge.CleanupEnv ctx) (clause : ArityClause ctx)
    (found : hasComplement clause.terms = true) : Proof clause.formula :=
  match clause with
  | .single term => by simp [terms, hasComplement] at found
  | .cons head tail =>
    let pair := Bridge.complementProof env head.val head.property
    if first : complement head.val ∈ tail.terms then
      let headIn := Proof.underRight tail.formula (Proof.schema (Bridge.sign true head))
      let otherIn := Proof.underLeft (Bridge.sign true head) (memberImplies pair.other tail
        (pair.other_eq ▸ first))
      Proof.mp pair.disjunction (Proof.mergeImplications headIn otherIn)
    else
      Proof.expand (Bridge.sign true head) (proveComplement env tail (by
        simpa [terms, hasComplement, first] using found))

end ArityClause
end Silmaril.Milawa.Level11
