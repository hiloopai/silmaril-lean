module

public import Silmaril.Logic.Milawa.Level2.Checker.Defs
public import Silmaril.Logic.Milawa.Level8.Inference.Defs
public import Silmaril.Logic.Milawa.Level8.RewriteIf.Fields.Defs

public section

namespace Silmaril.Milawa.Level8.RewriteIf

open Inference
open Level1 (Appeal)

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

def Terms.testFormula (args : Terms) : Formula := relation true args.x1 args.x2

def Terms.thenFormula (args : Terms) (mode : Bool) : Formula :=
  literal (negative args.x2) ⋎ relation mode args.y1 args.y2

def Terms.elseFormula (args : Terms) (mode : Bool) : Formula :=
  literal args.x2 ⋎ relation mode args.z1 args.z2

def Terms.goal (args : Terms) (same mode : Bool) : Formula :=
  relation mode args.lhs (args.rhs same)

def Terms.rule (args : Terms) (same mode : Bool) : Formula :=
  ∼args.testFormula ⋎ ∼(args.thenFormula mode) ⋎ ∼(args.elseFormula mode) ⋎ args.goal same mode

def template (same : Bool) : Terms :=
  if same then ⟨.var "X1", .var "X2", .var "Y", .var "W", .var "Z", .var "W"⟩
  else ⟨.var "X1", .var "X2", .var "Y1", .var "Y2", .var "Z1", .var "Z2"⟩

/-- Pinned RW.THEOREM-{EQUAL,IFF}-OF-IF-X-Y-Y and
RW.THEOREM-IFF-IMPLIES-{EQUAL,IFF}-IF-COMBINED. -/
def schema (same mode : Bool) : Formula := (template same).rule same mode

def Terms.bindings (args : Terms) (same : Bool) : Substitution :=
  [("X1", args.x1), ("X2", args.x2)] ++
    if same then [("Y", args.y1), ("Z", args.z1), ("W", args.y2)]
    else [("Y1", args.y1), ("Y2", args.y2), ("Z1", args.z1), ("Z2", args.z2)]

def Step.Facts (step : Step) (ctx : Context) : Prop :=
  schema step.test.same step.target.iffp ∈ ctx.theorems ∧
    match step.test with
    | .reflexive _ => reflexivityOfIff ∈ ctx.theorems
    | .rewritten _ _ => True

def Step.TestProof (step : Step) (ctx : Context) (proof : Option Appeal) : Prop :=
  match step.test with
  | .reflexive _ => proof = none
  | .rewritten _ child => ∃ p, proof = some p ∧ Level1.level.Accepts ctx p child.formula

/-- Normalize a conditional child from the source prepended left hypothesis
to the parent disjunct followed by the branch literal. -/
def normalize (ctx : Context) (box : Hypbox) (term : Term) (result : Formula)
    (proof : Appeal) : Option Appeal :=
  let goal := under box.formula (literal term ⋎ result)
  match clause box.left, clause box.right with
  | none, none => some proof
  | some _, none | none, some _ =>
    Level2.reduceStep ctx (.unsupported "RW.CREWRITE-TWIDDLE-BLDR") goal [proof] .none
  | some _, some _ =>
    Level2.reduceStep ctx (.unsupported "RW.CREWRITE-TWIDDLE2-BLDR") goal [proof] .none

def Step.branchProof (step : Step) (ctx : Context) (term : Term) (result : Formula)
    (proof : Appeal) : Option Appeal :=
  if step.test.conditional then normalize ctx step.target.box term result proof
  else some (expand (literal term) proof)

def Step.testProof (step : Step) (premise : Option Appeal) : Option Appeal :=
  match step.test with
  | .reflexive term =>
    some (addHypbox step.target.box.formula (theoremInstance reflexivityOfIff [("X", term)]))
  | .rewritten _ _ => premise

def Terms.combine (args : Terms) (same mode : Bool) (common : Option Formula)
    (test yes no : Appeal) : Appeal :=
  let goal := args.goal same mode
  let right := ∼(args.elseFormula mode) ⋎ goal
  let rest := ∼(args.thenFormula mode) ⋎ right
  let rule := addHypbox common (theoremInstance (schema same mode) (args.bindings same))
  let afterTest := consume common args.testFormula rest false test rule
  let afterThen := consume common (args.thenFormula mode) right false yes afterTest
  consume common (args.elseFormula mode) goal false no afterThen

def Step.compile (step : Step) (ctx : Context) (test : Option Appeal)
    (yes no : Appeal) : Option Appeal := do
  let args := step.terms
  let same := step.test.same
  let mode := step.target.iffp
  let common := step.target.box.formula
  let test ← step.testProof test
  let yes ← step.branchProof ctx (negative args.x2) (relation mode args.y1 args.y2) yes
  let no ← step.branchProof ctx args.x2 (relation mode args.z1 args.z2) no
  return args.combine same mode common test yes no

end Silmaril.Milawa.Level8.RewriteIf
