module

public import Silmaril.Logic.Milawa.Level2.Rules.Defs

/-!
# Native Level 2 dispatcher

The direct dispatcher follows the source guards for the additional branches and
uses the fixed Lean Level 1 fallback on the supported appeal syntax. The witness
path also expands and independently checks the resulting Level 1 appeal.
-/

@[expose] public section

namespace Silmaril.Milawa.Level2

def findRule (name : String) : Option Rule :=
  rules.find? (fun rule => rule.name == name)

/-- The wire decoder admits exact Level 2 names. The baseline treats each of
these tags as unsupported; the dedicated commute-or tag also works here. -/
def ruleFor : Method → Option Rule
  | .commuteOr => findRule "BUILD.COMMUTE-OR"
  | .unsupported name => findRule name
  | _ => none

def checkRule (ctx : Context) (method : Method) (result : Formula)
    (premises : List Formula) (extras : Option Substitution) : Bool :=
  match ruleFor method with
  | some rule => (rule.matchStep ctx result premises extras).isSome
  | none => checkStep ctx method result premises extras

mutual
  def check (ctx : Context) : Appeal → Bool
    | .node method result premises extras =>
      checkRule ctx method result (premises.map Appeal.conclusion) extras && checkList ctx premises

  def checkList (ctx : Context) : List Appeal → Bool
    | [] => true
    | first :: rest => check ctx first && checkList ctx rest
end

mutual
  /-- Produce a candidate Level 1 appeal by expanding all Level 2 nodes. Check
  the result with `witness` before using it as a proof. -/
  def expand (ctx : Context) : Appeal → Option Appeal
    | .node method result premises extras => do
      let inputs ← expandList ctx premises
      match ruleFor method with
      | none => some (.node method result inputs extras)
      | some rule => do
        let bindings ← rule.matchStep ctx result (premises.map Appeal.conclusion) extras
        rule.recipe.build bindings inputs

  def expandList (ctx : Context) : List Appeal → Option (List Appeal)
    | [] => some []
    | first :: rest => return (← expand ctx first) :: (← expandList ctx rest)
end

/-- An accepted direct appeal and its independently checked baseline witness
must have the same conclusion. -/
def witness (ctx : Context) (appeal : Appeal) : Option Appeal := do
  if !check ctx appeal then none else
    let proof ← expand ctx appeal
    if proof.conclusion = appeal.conclusion ∧ proof.check ctx = true then some proof else none

/-- Use this checker when baseline witness production is part of admission. -/
def checked (ctx : Context) (appeal : Appeal) : Bool :=
  (witness ctx appeal).isSome

end Silmaril.Milawa.Level2
