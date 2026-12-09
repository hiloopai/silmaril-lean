module

public import Silmaril.Logic.Milawa.Level11.Bridges.Use

/-! The six source forms of a negative literal and their checked normalization. -/

@[expose] public section

namespace Silmaril.Milawa.Level11

inductive NegativeForm where
  | not | ite | equalLeft | equalRight | iffLeft | iffRight

def NegativeForm.term : NegativeForm → Term → Term
  | .not, a => unary "NOT" a
  | .ite, a => ifTerm a nilTerm trueTerm
  | .equalLeft, a => call2 "EQUAL" nilTerm a
  | .equalRight, a => call2 "EQUAL" a nilTerm
  | .iffLeft, a => call2 "IFF" nilTerm a
  | .iffRight, a => call2 "IFF" a nilTerm

inductive NegativeSpine : Term → Type where
  | positive (term : Term) : NegativeSpine term
  | negative (form : NegativeForm) {guts : Term} (spine : NegativeSpine guts) :
      NegativeSpine (form.term guts)

def negativeSpine (term : Term) : NegativeSpine term :=
  match term with
  | .call "NOT" (.cons arg .nil) => .negative .not (negativeSpine arg)
  | .call "IF" (.cons arg (.cons (.quote (.symbol "NIL")) (.cons (.quote (.symbol "T")) .nil))) =>
    .negative .ite (negativeSpine arg)
  | .call "EQUAL" (.cons lhs (.cons rhs .nil)) =>
    if left : lhs = nilTerm then left.symm ▸
      (NegativeSpine.negative .equalLeft (negativeSpine rhs) :
        NegativeSpine (call2 "EQUAL" nilTerm rhs))
    else if right : rhs = nilTerm then right.symm ▸
      (NegativeSpine.negative .equalRight (negativeSpine lhs) :
        NegativeSpine (call2 "EQUAL" lhs nilTerm))
    else .positive _
  | .call "IFF" (.cons lhs (.cons rhs .nil)) =>
    if left : lhs = nilTerm then left.symm ▸
      (NegativeSpine.negative .iffLeft (negativeSpine rhs) :
        NegativeSpine (call2 "IFF" nilTerm rhs))
    else if right : rhs = nilTerm then right.symm ▸
      (NegativeSpine.negative .iffRight (negativeSpine lhs) :
        NegativeSpine (call2 "IFF" lhs nilTerm))
    else .positive _
  | _ => .positive _
termination_by structural term

def NegativeSpine.base {term : Term} : NegativeSpine term → Term
  | .positive term => term
  | .negative _ spine => spine.base

def NegativeSpine.polarity {term : Term} : NegativeSpine term → Bool → Bool
  | .positive _, want => want
  | .negative _ spine, want => spine.polarity (!want)

def NegativeSpine.normal {term : Term} (spine : NegativeSpine term) (negated : Bool) : Term :=
  if spine.polarity (!negated) then spine.base else unary "NOT" spine.base

def normalizeNots (negated : Bool) (term : Term) : Term :=
  (negativeSpine term).normal negated

namespace Bridge

local infix:60 " =ᶠ " => ArityFormula.eq
local prefix:75 "¬ᶠ" => ArityFormula.neg
local infixr:55 " ∨ᶠ " => ArityFormula.disj

variable {ctx : Context}

def sign (want : Bool) (a : ArityTerm ctx) : ArityFormula ctx :=
  if want then ¬ᶠ(a =ᶠ n) else a =ᶠ n

def notFromNil (env : CleanupEnv ctx) (a : ArityTerm ctx) :
    Proof (¬ᶠ(a =ᶠ n) ∨ᶠ sign true (notTerm env.toArities a)) :=
  Proof.implyTrans
    (Source.notWhenNil.inst1 (env.sourceOk .notWhenNil (by decide)) a _ rfl)
    (trueImpliesNonNil (env.sourceOk .notTrueOrNotNil (by decide)) (notTerm env.toArities a))

def nilFromNot (env : CleanupEnv ctx) (a : ArityTerm ctx) :
    Proof (¬ᶠ(sign true (notTerm env.toArities a)) ∨ᶠ (a =ᶠ n)) :=
  Proof.insertNegNeg (Proof.commute
    (Source.notWhenNotNil.inst1 (env.sourceOk .notWhenNotNil (by decide)) a
      ((a =ᶠ n) ∨ᶠ (notTerm env.toArities a =ᶠ n)) rfl))

def notFromNonNil (env : CleanupEnv ctx) (a : ArityTerm ctx) :
    Proof (¬ᶠ(sign true a) ∨ᶠ (notTerm env.toArities a =ᶠ n)) :=
  Proof.insertNegNeg
    (Source.notWhenNotNil.inst1 (env.sourceOk .notWhenNotNil (by decide)) a
      ((a =ᶠ n) ∨ᶠ (notTerm env.toArities a =ᶠ n)) rfl)

def equalityImpliesNil (env : CleanupEnv ctx) {a b : ArityTerm ctx}
    (eq : Proof (a =ᶠ b)) : Proof (¬ᶠ(b =ᶠ n) ∨ᶠ (a =ᶠ n)) :=
  transEqual (env.sourceOk .pequalTransitive (by decide)) (Proof.expand (¬ᶠ(b =ᶠ n)) eq)
    (Proof.schema (b =ᶠ n))

def equalitySymm (env : CleanupEnv ctx) {a b : ArityTerm ctx}
    (eq : Proof (a =ᶠ b)) : Proof (b =ᶠ a) :=
  Proof.mp eq (Source.pequalCommutes.inst2 (env.sourceOk .pequalCommutes (by decide)) a b _ rfl)

def negativeStandardize (env : CleanupEnv ctx) (form : NegativeForm) (a : ArityTerm ctx)
    (wf : termAt ctx (form.term a.val) = true) :
    Proof ((⟨form.term a.val, wf⟩ : ArityTerm ctx) =ᶠ notTerm env.toArities a) :=
  match form with
  | .not => Source.reflexivity.inst1 (env.sourceOk .reflexivity (by decide))
      (notTerm env.toArities a) _ rfl
  | .ite => equalitySymm env
      (Source.definitionOfNot.inst1 (env.sourceOk .definitionOfNot (by decide)) a
        (notTerm env.toArities a =ᶠ iteTerm env.toArities a n t) rfl)
  | .equalLeft => Source.standardizeEqualLeft.inst1
      (env.sourceOk .standardizeEqualLeft (by decide)) a _ rfl
  | .equalRight => Source.standardizeEqualRight.inst1
      (env.sourceOk .standardizeEqualRight (by decide)) a _ rfl
  | .iffLeft => Source.standardizeIffLeft.inst1
      (env.sourceOk .standardizeIffLeft (by decide)) a _ rfl
  | .iffRight => Source.standardizeIffRight.inst1
      (env.sourceOk .standardizeIffRight (by decide)) a _ rfl

def negativeImplies (env : CleanupEnv ctx) (form : NegativeForm) (a : ArityTerm ctx)
    (wf : termAt ctx (form.term a.val) = true) (want : Bool) :
    Proof (¬ᶠ(sign (!want) a) ∨ᶠ sign want ⟨form.term a.val, wf⟩) :=
  let standard := negativeStandardize env form a wf
  match want with
  | false => Proof.implyTrans (notFromNonNil env a) (equalityImpliesNil env standard)
  | true => Proof.implyTrans (notFromNil env a)
      (Proof.contrapose (equalityImpliesNil env (equalitySymm env standard)))

theorem negativeGuts_arity (form : NegativeForm) {a : Term}
    (wf : termAt ctx (form.term a) = true) : termAt ctx a = true := by
  cases form <;>
    simp [NegativeForm.term, termAt, unary, ifTerm, call2, nilTerm, trueTerm,
      Term.wellFormed, Arguments.wellFormed, Arguments.length] at wf ⊢ <;> exact wf.2

def spineBaseArity {term : Term} (spine : NegativeSpine term) (wf : termAt ctx term = true) :
    ArityTerm ctx :=
  match spine with
  | .positive term => ⟨term, wf⟩
  | .negative form sub => spineBaseArity sub (negativeGuts_arity form wf)

theorem spineBase_eq {term : Term} (spine : NegativeSpine term) (wf : termAt ctx term = true) :
    (spineBaseArity spine wf).val = spine.base := by
  induction spine with
  | positive term => rfl
  | negative form sub ih => exact ih _

def spineTransport (env : CleanupEnv ctx) {term : Term} (spine : NegativeSpine term)
    (wf : termAt ctx term = true) (want : Bool) :
    Proof (¬ᶠ(sign (spine.polarity want) (spineBaseArity spine wf)) ∨ᶠ sign want ⟨term, wf⟩) :=
  match term, spine with
  | _, .positive term => Proof.schema (sign want ⟨term, wf⟩)
  | _, .negative form sub =>
    Proof.implyTrans (spineTransport env sub (negativeGuts_arity form wf) (!want))
      (negativeImplies env form ⟨_, negativeGuts_arity form wf⟩ wf want)

structure Normalized (ctx : Context) (original : ArityTerm ctx) where
  term : ArityTerm ctx
  exactTerm : term.val = normalizeNots false original.val
  transport : Proof (¬ᶠ(sign true term) ∨ᶠ sign true original)

def normalizeProof (env : CleanupEnv ctx) (a : ArityTerm ctx) : Normalized ctx a := by
  let spine := negativeSpine a.val
  let base := spineBaseArity spine a.property
  have transported := spineTransport env spine a.property true
  by_cases pos : spine.polarity true = true
  · have transport : Proof (¬ᶠ(sign true base) ∨ᶠ sign true a) := by simpa [pos, base] using transported
    exact ⟨base, by simp [base, spine, normalizeNots, NegativeSpine.normal, spineBase_eq,
      show (negativeSpine a.val).polarity true = true from pos], transport⟩
  · have neg : spine.polarity true = false := by simpa using pos
    have transport : Proof (¬ᶠ(sign false base) ∨ᶠ sign true a) := by simpa [neg, base] using transported
    exact ⟨notTerm env.toArities base, by simp [base, spine, normalizeNots, NegativeSpine.normal,
      notTerm, ArityTerm.call1, unary, spineBase_eq,
      show (negativeSpine a.val).polarity true = false from neg],
      Proof.implyTrans (nilFromNot env base) transport⟩

end Bridge
end Silmaril.Milawa.Level11
