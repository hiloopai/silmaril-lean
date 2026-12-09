module

import Silmaril.Logic.Milawa.Level4.Thms
import Silmaril.Logic.Milawa.Level4.RewriteTrace.Thms
meta import Silmaril.Logic.Milawa.Level4.Checker.Defs

open Silmaril.Milawa
open Silmaril.Milawa.Level4
open Silmaril.Milawa.Level4.RewriteTrace
open Formula (pequal pnot por)

private def qnil : Term := .quote .nil
private def qt : Term := .quote .truth
private def x : Term := .var "X"
private def y : Term := .var "Y"
private def u : Term := .var "U"
private def call1 (name : String) (arg : Term) : Term := .call name (.ofList [arg])
private def call2 (name : String) (lhs rhs : Term) : Term := .call name (.ofList [lhs, rhs])
private def lit (arg : Term) : Formula := pnot (pequal arg qnil)

private def rule : Rule :=
  { name := "RULE"
    kind := "REWRITE"
    hypotheses := [⟨x, .strong, true, 2⟩, ⟨call1 "G" y, .weak, false, 4⟩]
    equiv := "REL"
    lhs := call1 "F" x
    rhs := y
    syntaxRestrictions := [.call "SYNTAX-ONLY" .nil]
    critical := [call1 "CRITICAL" y] }

private def left : Term := call1 "H" u
private def sigma : Substitution := [("X", left), ("Y", qt), ("X", qnil)]
private def source : Formula :=
  por (lit (call1 "NOT" x)) (por (lit (call1 "NOT" (call1 "G" y))) (lit (call2 "REL" (call1 "F" x) y)))
private def goalFormula : Formula := lit (call2 "REL" (call1 "F" left) qt)
private def first : Formula := pequal (call2 "IFF" left qt) qt
private def second : Formula := pequal (call2 "IFF" (call1 "G" qt) qt) qt
private def side : Formula := pequal (call1 "SIDE" u) u

private def plain : RewriteTrace.Extras := ⟨none, rule, sigma⟩
private def disjoined : RewriteTrace.Extras := ⟨some side, rule, sigma⟩
private def ctx : Context :=
  { arities := Level3.requiredArities ++ [("G", 1), ("F", 1), ("H", 1), ("CRITICAL", 1),
      ("REL", 2), ("SIDE", 1)]
    axioms := Wrapper.requiredAxioms
    theorems := [source, first, second, por side first, por side second] ++ Wrapper.requiredTheorems }

#guard sourceOk ctx .plain goalFormula [first, second] (some plain)
#guard sourceOk ctx .disjoined (por side goalFormula) [por side first, por side second] (some disjoined)
#guard !(sourceOk ctx .plain goalFormula [second, first] (some plain))
#guard !(sourceOk ctx .plain goalFormula [first, second, second] (some plain))
#guard !(sourceOk ctx .plain goalFormula [first, second] none)
#guard !(sourceOk ctx .plain goalFormula [first, second] (some disjoined))
#guard !(sourceOk ctx .disjoined (por side goalFormula) [por side first, por first second] (some disjoined))
#guard !(sourceOk ctx .disjoined (por goalFormula side) [por side first, por side second] (some disjoined))
#guard !(sourceOk ctx .plain goalFormula [pequal (call2 "IFF" left qnil) qt, second] (some plain))

-- The rule's uninstantiated, ordered clause must occur in the live theorem table.
#guard !(sourceOk { ctx with axioms := [source], theorems := [source.substitute sigma] }
  .plain goalFormula [first, second] (some plain))
#guard sourceOk { ctx with theorems := [source], axioms := [] }
  .plain goalFormula [first, second] (some plain)
#guard sourceOk { ctx with arities := ctx.arities.filter (fun a => a.1 != "IFF" && a.1 != "NOT") }
  .plain goalFormula [first, second] (some plain)

-- Arity checks use the first binding. The syntax restrictions need no arity entry.
#guard !(sourceOk { ctx with arities := ("REL", 1) :: ctx.arities }
  .plain goalFormula [first, second] (some plain))
#guard sourceOk { ctx with arities := ctx.arities ++ [("REL", 1)] }
  .plain goalFormula [first, second] (some plain)
#guard !(sourceOk { ctx with arities := ("CRITICAL", 2) :: ctx.arities }
  .plain goalFormula [first, second] (some plain))
#guard !(sourceOk { ctx with arities := ("SIDE", 2) :: ctx.arities }
  .disjoined (por side goalFormula) [por side first, por side second] (some disjoined))
#guard !(sourceOk ctx .plain goalFormula [first, second]
  (some { plain with rule := { rule with syntaxRestrictions := [.var "NIL"] } }))

-- Sigma permits duplicate keys and still checks every binding, even if unused or shadowed.
#guard !(sourceOk ctx .plain goalFormula [first, second]
  (some { plain with sigma := sigma ++ [("X", .call "ABSENT" .nil)] }))
#guard !(sourceOk ctx .plain goalFormula [first, second]
  (some { plain with sigma := sigma ++ [("T", qnil)] }))
#guard !(sourceOk ctx .plain goalFormula [first, second]
  (some { plain with sigma := ("X", qnil) :: sigma }))

private def repeatRule : Rule := { rule with hypotheses := [{ term := x }, { term := x }] }
private def repeatCtx : Context := { ctx with theorems := repeatRule.formula :: ctx.theorems }
#guard sourceOk repeatCtx .plain goalFormula [first, first] (some { plain with rule := repeatRule })
#guard !(sourceOk repeatCtx .plain goalFormula [first] (some { plain with rule := repeatRule }))

-- For zero children the rule remains instantiable. Lambda bodies stay fixed.
private def emptyRule : Rule := { rule with hypotheses := [], lhs := .lambda ["X"] x (.ofList [x]) }
private def emptyCtx : Context := { ctx with theorems := emptyRule.formula :: ctx.theorems }
private def emptyGoal : Formula := lit (call2 "REL" (.lambda ["X"] x (.ofList [left])) qt)
private def emptyDisjoined : RewriteTrace.Extras := { disjoined with rule := emptyRule }
#guard sourceOk emptyCtx .disjoined (por side emptyGoal) [] (some emptyDisjoined)
#guard !(sourceOk { emptyCtx with arities := ("SIDE", 2) :: ctx.arities }
  .disjoined (por side emptyGoal) [] (some emptyDisjoined))

private def appeal (e : RewriteTrace.Extras) (claim : Formula) (children : List Formula) : Appeal :=
  .node (.ofName e.mode.tag) claim (children.map (fun f => .node .theorem f [] .none)) (.rewriteTrace e)

example : ∃ w, Level1.level.Accepts ctx w goalFormula := by
  apply Level4.checked_witness (appeal := appeal plain goalFormula [first, second])
  change Level4.level.check ctx _ = some goalFormula
  decide

example : ∃ w, Level1.level.Accepts ctx w (por side goalFormula) := by
  apply Level4.checked_witness (appeal := appeal disjoined (por side goalFormula) [por side first, por side second])
  change Level4.level.check ctx _ = some (por side goalFormula)
  decide

example : ∃ w, Level1.level.Accepts emptyCtx w (por side emptyGoal) := by
  apply Level4.checked_witness (appeal := appeal emptyDisjoined (por side emptyGoal) [])
  change Level4.level.check emptyCtx _ = some (por side emptyGoal)
  decide

#print axioms RewriteTrace.sourceOk_iff
#print axioms RewriteTrace.derives
