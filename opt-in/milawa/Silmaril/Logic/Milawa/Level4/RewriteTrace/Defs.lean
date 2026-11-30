module

public import Silmaril.Logic.Milawa.Level4.Gates.Defs
public import Silmaril.Logic.Milawa.RewriteTrace.Defs

public section

namespace Silmaril.Milawa.Level4.Rewrite

open Level3 (Nodes appendNode)

local infix:64 " ≐ " => Formula.pequal
local infixr:55 " ⋎ " => Formula.por
local prefix:65 "∼" => Formula.pnot

def variant : String → Option Bool
  | "RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA1" => some false
  | "RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA2" => some true
  | _ => none

private def under (p : Option Formula) (f : Formula) : Formula :=
  p.elim f (fun left => left ⋎ f)

private def nonNil (term : Term) : Formula := ∼(term ≐ nilTerm)

private def target (rule : RewriteRule) (sigma : Substitution) : Formula :=
  nonNil (applyTerm rule.equiv [rule.lhs.substitute sigma, rule.rhs.substitute sigma])

private def obligation (hyp : Term) : Formula := notTerm hyp ≐ nilTerm

private def asIffTrue (hyp : Term) : Formula := applyTerm "IFF" [hyp, trueTerm] ≐ trueTerm

def theoremClaim (rule : RewriteRule) : Formula :=
  rule.hyps.foldr (fun hyp rest => ∼(obligation hyp) ⋎ rest) (target rule [])

private def shapeGuard (arity : String → Nat → Bool) (disjoined : Bool) (trace : RewriteTrace)
    (claim : Formula) (children : List Formula) : Bool :=
  let rule := trace.rule
  let common := trace.disjunct
  common.isSome == disjoined &&
    common.all (Formula.wellFormed arity) &&
    functionName rule.equiv && arity rule.equiv 2 &&
    rule.lhs.wellFormed arity && rule.rhs.wellFormed arity &&
    rule.hyps.all (Term.wellFormed arity) && rule.critical.all (Term.wellFormed arity) &&
    rule.restrictions.all (Term.wellFormed (fun _ _ => true)) &&
    trace.sigma.all (fun (name, term) => variableName name && term.wellFormed arity) &&
    children == (rule.hyps.map (fun hyp => under common (asIffTrue (hyp.substitute trace.sigma)))) &&
    claim == under common (target rule trace.sigma)

/-- The source environment test is exact formula membership. In lowering the
same test is discharged once, by the emitted baseline theorem node. -/
def guard (ctx : Context) (disjoined : Bool) (trace : RewriteTrace) (claim : Formula)
    (children : List Formula) : Bool :=
  shapeGuard (Admission.arity ctx) disjoined trace claim children &&
    decide (theoremClaim trace.rule ∈ ctx.theorems)

private def proveHyp (common : Option Formula) (hyp : Term) (child : Nat) (nodes : Nodes) :
    Nat × Nodes :=
  let x := Term.var "X"
  let (leaf, nodes) := appendNode nodes .theorem (∼(asIffTrue x) ⋎ obligation x) []
  let rule := ∼(asIffTrue hyp) ⋎ obligation hyp
  let (base, nodes) := appendNode nodes .instantiation rule [leaf] (some [("X", hyp)])
  let (base, nodes) := match common with
    | some p => appendNode nodes .expansion (p ⋎ rule) [base]
    | none => (base, nodes)
  let method := if common.isSome then "BUILD.DISJOINED-MODUS-PONENS" else "BUILD.MODUS-PONENS"
  appendNode nodes (.unsupported method) (under common (obligation hyp)) [child, base]

def lower (arity : String → Nat → Bool) (disjoined : Bool) (trace : RewriteTrace)
    (claim : Formula) (children : List Nat) (nodes : Nodes) : Option (Nat × Nodes) := do
  let claims ← children.mapM fun i => (nodes[i]?).map Level2.DagNode.conclusion
  if !shapeGuard arity disjoined trace claim claims then none else
    let common := trace.disjunct
    let theoremFormula := theoremClaim trace.rule
    let (leaf, nodes) := appendNode nodes .theorem theoremFormula []
    let base := theoremFormula.substitute trace.sigma
    let (inst, nodes) := appendNode nodes .instantiation base [leaf] (some trace.sigma)
    let (inst, nodes) := match common with
      | some p => appendNode nodes .expansion (p ⋎ base) [inst]
      | none => (inst, nodes)
    let result := target trace.rule trace.sigma
    let hyps := trace.rule.hyps.map (Term.substitute trace.sigma)
    let tails := hyps.scanr (fun hyp rest => ∼(obligation hyp) ⋎ rest) result
    let method := if disjoined then "BUILD.DISJOINED-MODUS-PONENS" else "BUILD.MODUS-PONENS"
    return ((children.zip hyps).zip (tails.drop 1)).foldl
      (fun (current, graph) ((child, hyp), tail) =>
        let (known, graph) := proveHyp common hyp child graph
        appendNode graph (.unsupported method) (under common tail) [known, current])
      (inst, nodes)

end Silmaril.Milawa.Level4.Rewrite
