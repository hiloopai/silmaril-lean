module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Defs
public import Silmaril.Logic.Consequence.Resolution.Defs
public import Silmaril.Logic.Smt.SExpr.Writer.Defs

/-! A Boolean SMT encoding of lowered constant-level TLA+ obligations. -/

namespace Silmaril.Logic.Temporal.TLA.Smt

open DataElab
open ProofFrontEnd (Interpretation Obligation Proposition noPrimitives)
open Silmaril.Logic.Smt (SE)
open Silmaril.Consequence.Resolution (mkAnd mkOr neg)

universe u

@[expose] public section

/-- The operands admitted in an equality atom. -/
inductive Scalar where
  | rigid (id : Resolution.BindingId)
  | numeral (n : Nat)
  | boolean (b : Bool)
  deriving DecidableEq

def Scalar.term : Scalar → Term noPrimitives
  | .rigid id => .rigid id
  | .numeral n => .numeral n
  | .boolean b => .boolean b

noncomputable def Scalar.eval {V : Type u} (model : Interpretation V) (v : Valuation V)
    (scalar : Scalar) : V :=
  scalar.term.eval (signature := noPrimitives) model.operations model.booleans
    (fun _ _ admitted => nomatch admitted) v (fun _ => model.operations.enum [])

/-- Retain the exact source term as an index of the accepted syntax. -/
inductive Formula : Term noPrimitives → Type where
  | boolean (b : Bool) : Formula (.boolean b)
  | eq (negated : Bool) (l r : Scalar) : Formula (.eq negated l.term r.term)
  | not {t : Term noPrimitives} : Formula t → Formula (.not t)
  | and {l r : Term noPrimitives} : Formula l → Formula r → Formula (.logic .and l r)
  | or {l r : Term noPrimitives} : Formula l → Formula r → Formula (.logic .or l r)

def Scalar.reify : (t : Term noPrimitives) → Option { s : Scalar // s.term = t }
  | .rigid id => some ⟨.rigid id, rfl⟩
  | .numeral n => some ⟨.numeral n, rfl⟩
  | .boolean b => some ⟨.boolean b, rfl⟩
  | _ => none

/-- Refuse every term outside the fragment, including unsupported operands of equality. -/
def Formula.reify : (t : Term noPrimitives) → Option (Formula t)
  | .boolean b => some (.boolean b)
  | .eq negated l r => do
    let ⟨l, hl⟩ ← Scalar.reify l
    let ⟨r, hr⟩ ← Scalar.reify r
    return hl ▸ hr ▸ (Formula.eq negated l r)
  | .not t => .not <$> reify t
  | .logic .and l r => return .and (← reify l) (← reify r)
  | .logic .or l r => return .or (← reify l) (← reify r)
  | _ => none

/-- An ordered equality pair. Disequality uses the same atom under negation. -/
abbrev Atom := Scalar × Scalar

def Formula.atoms {t : Term noPrimitives} : Formula t → List Atom
  | .boolean _ => []
  | .eq _ l r => [(l, r)]
  | .not t => t.atoms
  | .and l r | .or l r => l.atoms ++ r.atoms

def atomName (i : Nat) : String := String.ofList ('p' :: Nat.toDigits 10 i)

/-- Translate the shared Boolean fragment using the backend's equality encoder. -/
def Formula.encodeWith (atom : Scalar → Scalar → Option SE) {t : Term noPrimitives} :
    Formula t → Option SE
  | .boolean b => some (.atom (if b then "true" else "false"))
  | .eq negated l r => do
    let φ ← atom l r
    return if negated then neg φ else φ
  | .not t => neg <$> t.encodeWith atom
  | .and l r => return mkAnd [← l.encodeWith atom, ← r.encodeWith atom]
  | .or l r => return mkOr [← l.encodeWith atom, ← r.encodeWith atom]

def encodeAtom (atoms : List Atom) (l r : Scalar) : Option SE :=
  (fun i => SE.atom (atomName i)) <$> atoms.idxOf? (l, r)

def Formula.encode (atoms : List Atom) {t : Term noPrimitives} (formula : Formula t) : Option SE :=
  formula.encodeWith (encodeAtom atoms)

/-- The original preceding module assumptions and local hypotheses, in that order. -/
def premises (obligation : Obligation) : List Proposition :=
  obligation.assumptions.map (·.proposition) ++ obligation.hypotheses.map (·.proposition)

/-- The Boolean abstraction and the assertion trees for the backend. -/
structure Problem where
  atoms : List Atom
  premises : List SE
  goal : SE

def Problem.assertions (problem : Problem) : List SE :=
  problem.premises ++ [neg problem.goal]

/-- Render the solver request from the same assertion trees used for proof replay. -/
def Problem.smtlib (problem : Problem) : List UInt8 :=
  Logic.Smt.SExpr.Writer.renderForms <|
    [.list [.atom "set-logic", .atom "QF_UF"]] ++
    (List.range problem.atoms.length).map (fun i =>
      .list [.atom "declare-const", .atom (atomName i), .atom "Bool"]) ++
    problem.assertions.map (fun t => .list [.atom "assert", t]) ++
    [.list [.atom "check-sat"]]

inductive Error where
  | unsupportedPremise (index : Nat)
  | unsupportedGoal
  deriving DecidableEq, Repr

abbrev ReifiedPremise := (p : Proposition) × Formula p.term

def reifyPremise (input : Proposition × Nat) : Except Error ReifiedPremise :=
  match Formula.reify input.1.term with
  | some f => .ok ⟨input.1, f⟩
  | none => .error (.unsupportedPremise input.2)

def encodePremiseWith (atom : Scalar → Scalar → Option SE) (input : ReifiedPremise × Nat) :
    Except Error SE :=
  match input.1.2.encodeWith atom with
  | some φ => .ok φ
  | none => .error (.unsupportedPremise input.2)

def encodePremise (atoms : List Atom) (input : ReifiedPremise × Nat) : Except Error SE :=
  encodePremiseWith (encodeAtom atoms) input

/-- Reify the exact terms of the obligation and intern their equality atoms. -/
def encode (obligation : Obligation) : Except Error Problem := do
  let inputs ← (premises obligation).zipIdx.mapM reifyPremise
  let some goal := Formula.reify obligation.goal.term | .error .unsupportedGoal
  let atoms := (inputs.flatMap (·.2.atoms) ++ goal.atoms).eraseDups
  let hypotheses ← inputs.zipIdx.mapM (encodePremise atoms)
  let some conclusion := goal.encode atoms | .error .unsupportedGoal
  .ok ⟨atoms, hypotheses, conclusion⟩

/-- A source obligation for which the encoder produced a backend problem. -/
structure Admitted where
  obligation : Obligation
  problem : Problem
  encoded : encode obligation = .ok problem

def admit (obligation : Obligation) : Except Error Admitted :=
  match h : encode obligation with
  | .ok problem => .ok ⟨obligation, problem, h⟩
  | .error e => .error e

end

end Silmaril.Logic.Temporal.TLA.Smt
