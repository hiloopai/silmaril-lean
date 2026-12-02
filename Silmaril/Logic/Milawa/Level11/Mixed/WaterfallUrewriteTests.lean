module

import Silmaril.Logic.Milawa.Level11.Mixed.Thms
import Silmaril.Logic.Milawa.Level11.History.Thms
import Silmaril.Logic.Milawa.Level11.Waterfall.Thms
import Silmaril.Logic.Milawa.Level11.Rewrite.Unconditional.Thms
import Silmaril.Logic.Milawa.Level9.Live.Thms
meta import Silmaril.Logic.Milawa.Level11.Mixed.Defs

namespace Silmaril.Milawa.Level11.Mixed.WaterfallUrewriteTests

open Waterfall (Forest Waterstep stop splitExtras)
open ClauseRewrite.Live (TraceRecord)

set_option maxRecDepth 4096

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def target := unary "F" trueTerm
private def yesDef : Definition := ⟨"F", ["X"], trueTerm⟩
private def noDef : Definition := ⟨"F", ["X"], nilTerm⟩
private def world : World :=
  { index := 5, urwn := 1, depth := 2, liftlimit := 1, splitlimit := 1, defs := [yesDef, noDef] }
private def shadow : World := { world with defs := [noDef, yesDef] }
private def worlds := [world, shadow]
private def before : Clause := [a, target, b]
private def residual : Clause := [a, trueTerm, b]
private def closed : Clause := [a, unary "NOT" a]
private def old : Goals := [before, closed, [c]]
private def current : Goals := [residual, [c]]

private def claimOf (clause : Clause) : Formula := (clauseFormula clause).getD (literal nilTerm)
private def fail (term : Term) : TraceRecord := .leaf ⟨⟨[], []⟩, term, term, true⟩ .fail
private def ground : TraceRecord := .ground ⟨⟨[], []⟩, target, trueTerm, true⟩ 2
private def traces : List TraceRecord := [fail a, ground, fail b]
private def tuple (xs : List Object) : Object := xs.foldr .cons .nil
private def strategy : Object := tuple [.symbol "UREWRITE", .symbol "NOLIFT-SPLIT"]
private def one (tree : Waterstep) : Forest := .cons tree .nil
private def closedSplit (goal : Clause) : Waterstep := .node "SPLIT" goal (splitExtras ⟨false, 1, 1⟩) .nil
private def records (first : Waterstep) : Forest := .cons first (.cons (closedSplit closed) (one (stop [c])))
private def rewrite (mode : Rewrite.Unconditional.FirstMode) (children : Forest) : Waterstep :=
  .urewrite before ⟨"DEFAULT", mode⟩ children
private def slowNode := rewrite (.slow traces) (one (stop residual))
private def slow : Waterfall.Extras := ⟨records slowNode, "DEFAULT", strategy, 1, 5, false, false⟩
private def fast : Waterfall.Extras :=
  { slow with records := records (rewrite .fast (one (stop residual))), ufast := true }

private def ctx : Context :=
  {
    arities := Envelope.Source.fixedArities ++ [("F", 1), ("G", 1), ("H", 1)]
    definitions := [noDef]
    axioms := Envelope.Source.axiomGates ++ [yesDef.equation, noDef.equation] ++ current.map claimOf
    theorems := Envelope.Source.theoremGates ++ [claimOf residual]
  }

private def primitive : Extras := .inherited (.inherited (.inherited (.inherited
  (.inherited (.inherited .none)))))
private def ax (f : Formula) : Core := .node .axiom f [] primitive
private def thm (f : Formula) : Core := .node .theorem f [] primitive
private def children : List Core := [thm (claimOf residual), ax (literal c)]

private def skeleton (extras : Waterfall.Extras) (before after : Goals) (claim : Formula)
    (children : List Core) : Core :=
  .node Envelope.localMethod claim children
    (.skeleton (.step after (.waterfall extras) (.original before)))

private def expand (child : Core) : Core :=
  .node .expansion (.por (literal b) child.claim) [child] primitive

private def appeal (worlds : List World) (core : Core) : Appeal :=
  ⟨"LEVEL11.PROOFP", core.claim, [], some ⟨[noDef, yesDef], worlds, core⟩⟩

private def root (extras : Waterfall.Extras) (children : List Core) : Core :=
  skeleton extras old current (claimOf before) children

private def mixed := appeal worlds (expand (root slow children))

-- A successful slow or fast rewrite reaches its residual at depth zero.
-- An unchanged row still reaches NOLIFT-SPLIT at the original depth.
#guard Waterfall.recompute ctx worlds slow old == some slow.records
#guard proofp ctx mixed
#guard proofp ctx (appeal worlds (root fast children))
#guard !(proofp ctx (appeal worlds.reverse (root slow children)))
#guard !(proofp ctx (appeal worlds (root slow children.reverse)))
#guard !(proofp ctx (appeal worlds (root slow children.dropLast)))

example (accepted : proofp ctx mixed = true) : ∃ proof, Level1.level.Accepts ctx proof mixed.claim :=
  check_witness (input := mixed) (accepts_iff.mpr ⟨accepted, rfl⟩)

-- With one more unit of depth the successful rewrite reaches the suffix,
-- and that SPLIT closes the recursive child before Level 9 rebuilds its parent.
private def deep : Waterfall.Extras :=
  { slow with maxDepth := 2, records := records (rewrite (.slow traces) (one (closedSplit residual))) }
#guard Waterfall.recompute ctx worlds deep old == some deep.records
#guard proofp ctx (appeal worlds (skeleton deep old [[c]] (claimOf before) [ax (literal c)]))

#guard !(proofp ctx (appeal worlds (root { slow with
  records := records (rewrite (.slow traces.reverse) (one (stop residual))) } children)))
#guard !(proofp ctx (appeal worlds (root { fast with
  records := records (.node "UREWRITE" before (tuple [.symbol "DEFAULT", .truth, .nat 0])
    (one (stop residual))) } children)))
#guard !(proofp ctx (appeal worlds (root { fast with
  records := records (.urewrite before ⟨"OTHER", .fast⟩ (one (stop residual))) } children)))
#guard !(proofp ctx (appeal worlds (root { fast with
  records := records (rewrite .fast (one (stop residual))), ufast := false } children)))

private def badChildren := records (rewrite .fast (.cons (stop [c]) (one (stop residual))))
#guard !(proofp ctx (appeal worlds (skeleton { fast with records := badChildren } old
  [[c], residual, [c]] (claimOf before) [ax (literal c), thm (claimOf residual), ax (literal c)])))

private def decodeTerm : Object → Option Term
  | .symbol "TARGET" => some target
  | .symbol "QUOTED-T" => some trueTerm
  | .symbol name => if variableName name then some (.var name) else none
  | _ => none

private def rawRecord (traceSlot : Object) : Object :=
  let stop := .cons (.cons (.symbol "STOP") (tuple [.symbol "A", .symbol "QUOTED-T", .symbol "B"]))
    (.cons .nil .nil)
  .cons (.cons (.symbol "UREWRITE") (tuple [.symbol "A", .symbol "TARGET", .symbol "B"]))
    (.cons (tuple [.symbol "DEFAULT", .truth, traceSlot]) (tuple [stop]))

private def raw (traceSlot : Object) : Object :=
  tuple [tuple [rawRecord traceSlot], .symbol "DEFAULT", strategy, .nat 1, .nat 5, .truth, .nil]

#guard Waterfall.rawSourceOk decodeTerm ctx worlds "WATERFALL" (raw .nil) [before] [residual]
#guard !(Waterfall.rawSourceOk decodeTerm ctx worlds "WATERFALL" (raw (.nat 0)) [before] [residual])

private def conditionalSuffix (name : String) : Waterfall.Extras :=
  { fast with strategy := tuple [.symbol "UREWRITE", .symbol name, .symbol "NOLIFT-SPLIT"] }
#guard (Waterfall.recompute ctx worlds (conditionalSuffix "CREWRITE") old).isSome
#guard (Waterfall.recompute ctx worlds (conditionalSuffix "CREWRITE-ONCE") old).isSome
#guard (Waterfall.recompute ctx worlds (conditionalSuffix "CREWRITE") [before]).isSome
#guard (Waterfall.recompute ctx worlds { conditionalSuffix "CREWRITE" with maxDepth := 2 } [before]).isSome

private def x : Term := .var "X"
private def lhs := unary "F" a
private def middle := unary "G" a
private def firstRule : Rule := ⟨"F-STEP", "OUTSIDE", [], "IFF", unary "F" x, unary "G" x, [], []⟩
private def secondRule : Rule := ⟨"G-STEP", "OUTSIDE", [], "IFF", unary "G" x, unary "H" x, [], []⟩
private def rules (first : Rule) : Theory :=
  .node "F" .empty (.node "G" .empty .empty [("OUTSIDE", [secondRule])]) [("OUTSIDE", [first])]
private def ruleWorld (first : Rule) : World := { world with theories := [("RULES", rules first)] }
private def ruleCtx : Context :=
  { ctx with
    axioms := literal middle :: ctx.axioms
    theorems := firstRule.formula :: secondRule.formula :: ctx.theorems }
private def singletonRewrite : Waterfall.Extras :=
  ⟨one (.urewrite [lhs] ⟨"RULES", .fast⟩ (one (stop [middle]))),
    "RULES", tuple [.symbol "UREWRITE"], 2, 5, true, false⟩

-- Resetting the strategy here would take the second rewrite G -> H.
#guard proofp ruleCtx (appeal [ruleWorld firstRule]
  (skeleton singletonRewrite [[lhs]] [[middle]] (literal lhs) [ax (literal middle)]))
#guard (Waterfall.recompute ruleCtx [ruleWorld { firstRule with restrictions := [Level8.binary "+" (.quote (.nat 1073741823)) (.quote (.nat 1))] }]
  { singletonRewrite with strategy } [[lhs]]).isNone

#print axioms Level9.Live.Computation.build_checked
#print axioms Rewrite.Unconditional.forward_rowOk
#print axioms Rewrite.Unconditional.row_witness
#print axioms Waterfall.runForest_spec
#print axioms Waterfall.backward_witness
#print axioms Skeleton.history_witness
#print axioms check_witness
#print axioms check_sound

end Silmaril.Milawa.Level11.Mixed.WaterfallUrewriteTests
