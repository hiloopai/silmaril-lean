module

public import Silmaril.Logic.Temporal.TLA.Smt.Defs
public import Silmaril.Logic.Consequence.Resolution.RigidEquality.Defs

/-! Encode the rigid equality fragment of lowered constant-level TLA+ obligations. -/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Smt.RigidEquality

open ProofFrontEnd (Interpretation Obligation)
open DataElab (Valuation)
open Resolution (BindingId)
open Silmaril.Logic.Temporal.TLA.Smt (Scalar Error premises reifyPremise encodePremiseWith)
open Silmaril.Logic.Smt (SE)
open Silmaril.Consequence.Resolution (neg)
open Silmaril.Consequence.Resolution.RigidEquality (Declarations Model Symbol eq)

def declaredId : Scalar → Option BindingId
  | .rigid (id@(.declared _)) => some id
  | _ => none

def symbolName (index : Nat) : String :=
  String.ofList ('r' :: (Nat.repr index).toList)

/-- Number the referenced identities in order of first occurrence. -/
def identities (atoms : List Smt.Atom) : List BindingId :=
  (atoms.flatMap fun (l, r) => [l, r].filterMap declaredId).eraseDups

def encodeAtom (ids : List BindingId) (l r : Scalar) : Option SE := do
  let i ← ids.idxOf? (← declaredId l)
  let j ← ids.idxOf? (← declaredId r)
  return eq (symbolName i) (symbolName j)

def symbolIdentity (ids : List BindingId) (name : String) : Option BindingId := do
  let 'r' :: digits := name.toList | none
  let index ← (String.ofList digits).toNat?
  ids[index]?

/-- One uninterpreted sort suffices for the single TLA+ value carrier. -/
def symbolDeclarations (ids : List BindingId) : Declarations :=
  (List.range ids.length).map fun i => (symbolName i, "U")

/-- Interpret each declared solver symbol by its corresponding rigid source value. -/
def assignment {V : Type} (ids : List BindingId) (model : Interpretation V) (v : Valuation V) :
    Model (symbolDeclarations ids) where
  carriers := ⟨fun _ => V, fun _ => ⟨model.booleans.trueValue⟩⟩
  operation symbol _ := match symbol with
    | .rigid name _ =>
      ((symbolIdentity ids name).map v.rigid).getD model.booleans.trueValue

structure Problem where
  ids : List BindingId
  premises : List SE
  goal : SE

def Problem.declarations (problem : Problem) : Declarations :=
  symbolDeclarations problem.ids

def Problem.assertions (problem : Problem) : List SE :=
  problem.premises ++ [neg problem.goal]

/-- Render the same declarations and assertions used during replay. -/
def Problem.smtlib (problem : Problem) : List UInt8 :=
  Logic.Smt.SExpr.Writer.renderForms <|
    [.list [.atom "set-logic", .atom "QF_UF"], .list [.atom "declare-sort", .atom "U", .atom "0"]] ++
    problem.declarations.map (fun (name, sort) =>
      .list [.atom "declare-const", .atom name, .atom sort]) ++
    problem.assertions.map (fun φ => .list [.atom "assert", φ]) ++
    [.list [.atom "check-sat"]]

/-- Encode every preceding module assumption and local hypothesis, then the goal. -/
def encode (obligation : Obligation) : Except Error Problem := do
  let inputs ← (premises obligation).zipIdx.mapM reifyPremise
  let some goal := Smt.Formula.reify obligation.goal.term | .error .unsupportedGoal
  let ids := identities (inputs.flatMap (·.2.atoms) ++ goal.atoms)
  let hypotheses ← inputs.zipIdx.mapM (encodePremiseWith (encodeAtom ids))
  let some conclusion := goal.encodeWith (encodeAtom ids) | .error .unsupportedGoal
  .ok ⟨ids, hypotheses, conclusion⟩

structure Admitted where
  obligation : Obligation
  problem : Problem
  encoded : encode obligation = .ok problem

def admit (obligation : Obligation) : Except Error Admitted :=
  match h : encode obligation with
  | .ok problem => .ok ⟨obligation, problem, h⟩
  | .error e => .error e

end Silmaril.Logic.Temporal.TLA.Smt.RigidEquality
