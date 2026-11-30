module

public import Silmaril.Logic.Milawa.Level4.Defs
public import Silmaril.Logic.Milawa.Level5.ClauseUpdate.Defs

public section

namespace Silmaril.Milawa.Level5.Eqtrace

open Level3 (Nodes appendNode)
open Level4 (trueTerm nilTerm applyTerm notTerm negativeGuts)
open ClauseUpdate (literal disjoin)

private def constantSize : Object → Nat
  | .symbol _ => 1
  | .nat n => n
  | .cons a b => constantSize a + constantSize b + 1

private def objectLess : Object → Object → Bool
  | .nat a, .nat b => a < b
  | .nat _, _ => true
  | _, .nat _ => false
  | .symbol a, .symbol b => a.toList.lex b.toList
  | .symbol _, .cons .. => true
  | .cons .., .symbol _ => false
  | .cons a b, .cons c d => if a == c then objectLess b d else objectLess a c

private structure Counts where
  vars : Nat
  calls : Nat
  constants : Nat

mutual
  private def sizes : Term → Counts
    | .var _ => ⟨1, 0, 0⟩
    | .quote value => ⟨0, 0, constantSize value⟩
    | .call _ args | .lambdaApp _ _ args =>
      let counts := sizesArgs args
      { counts with calls := counts.calls + 1 }

  private def sizesArgs : Arguments → Counts
    | .nil => ⟨0, 0, 0⟩
    | .cons a rest =>
      let ⟨av, af, ac⟩ := sizes a
      let ⟨bv, bf, bc⟩ := sizesArgs rest
      ⟨av + bv, af + bf, ac + bc⟩
end

/-- Variable count, call count, quoted object size, then the raw Milawa order.
Only a lambda's actual arguments contribute to its counts. -/
def termLess (lhs rhs : Term) : Bool :=
  let l := sizes lhs
  let r := sizes rhs
  if l.vars != r.vars then l.vars < r.vars
  else if l.calls != r.calls then l.calls < r.calls
  else if l.constants != r.constants then l.constants < r.constants
  else objectLess lhs.toObject rhs.toObject

private def Endpoints.relation (ends : Endpoints) : Term :=
  applyTerm (if ends.iffMode then "IFF" else "EQUAL") [ends.lhs, ends.rhs]

def Endpoints.claim (ends : Endpoints) : Formula := .pequal ends.relation trueTerm

private def Endpoints.flipped (ends : Endpoints) : Endpoints :=
  ⟨ends.rhs, ends.lhs, ends.iffMode⟩

private def Endpoints.ordered (ends : Endpoints) (a b : Term) : Bool :=
  (a == ends.lhs && b == ends.rhs) || (a == ends.rhs && b == ends.lhs)

private def Endpoints.wellFormed (arity : String → Nat → Bool) (ends : Endpoints) : Bool :=
  ends.lhs.wellFormed arity && ends.rhs.wellFormed arity

private def Hypbox.formula (box : Hypbox) : Option Formula :=
  match disjoin (box.left.map literal), disjoin (box.right.map literal) with
  | some l, some r => some (.por l r)
  | none, r => r
  | l, none => l

private structure Hypothesis where
  term : Term
  lhs : Term
  rhs : Term
  inLeft : Bool

private def isConstant : Term → Bool
  | .quote _ => true
  | _ => false

private def Kind.hypothesis (kind : Kind) (ends : Endpoints) (inLeft : Bool)
    (term : Term) : Option Hypothesis := do
  match kind with
  | .secondary =>
    if !ends.iffMode && ends.ordered term nilTerm then some ⟨term, term, nilTerm, inLeft⟩ else none
  | .negativeIff =>
    let guts ← negativeGuts term
    if ends.iffMode && (!isConstant guts || guts == nilTerm) && ends.ordered guts trueTerm then
      some ⟨term, guts, trueTerm, inLeft⟩
    else none
  | .primary | .directIff =>
    let .call name (.cons a (.cons b .nil)) ← negativeGuts term | none
    let iff := kind == .directIff
    if ends.iffMode == iff && name == (if iff then "IFF" else "EQUAL") && ends.ordered a b then
      some ⟨term, a, b, inLeft⟩
    else none
  | _ => none

private def step (nodes : Nodes) (method : String) (claim : Formula) (inputs : List Nat) :
    Nat × Nodes :=
  appendNode nodes (.unsupported method) claim inputs

private def theoremInstance (nodes : Nodes) (formula : Formula) (sigma : Substitution) :
    Nat × Nodes :=
  let (leaf, nodes) := appendNode nodes .theorem formula []
  appendNode nodes .instantiation (formula.substitute sigma) [leaf] (some sigma)

private def refuteNegation (hyp guts : Term) (nodes : Nodes) : Nat × Nodes :=
  let x := Term.var "X"
  let ax := Formula.por (literal x) (.pequal (notTerm x) trueTerm)
  let (theoremIndex, nodes) := theoremInstance nodes ax [("X", guts)]
  let normal := Formula.pequal hyp (notTerm guts)
  let (normalized, nodes) := step nodes "CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR" normal []
  let (expanded, nodes) := appendNode nodes .expansion (.por (literal guts) normal) [normalized]
  let (related, nodes) := step nodes "BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL"
    (.por (literal guts) (.pequal hyp trueTerm)) [expanded, theoremIndex]
  step nodes "BUILD.DISJOINED-NOT-NIL-FROM-T" (.por (literal guts) (literal hyp)) [related]

private def direct (kind : Kind) (hyp : Hypothesis) (ends : Endpoints) (nodes : Nodes) :
    Nat × Nodes := Id.run do
  let h := hyp.term
  let p := literal h
  let forward : Endpoints := ⟨hyp.lhs, hyp.rhs, ends.iffMode⟩
  let (proved, nodes) := match kind with
    | .secondary =>
      let (base, nodes) := appendNode nodes .propositionalSchema (.por p (.pequal h nilTerm)) []
      step nodes "BUILD.DISJOINED-EQUAL-FROM-PEQUAL" (.por p forward.claim) [base]
    | .negativeIff =>
      let (negative, nodes) := refuteNegation h hyp.lhs nodes
      let x := Term.var "X"
      let template : Endpoints := ⟨x, trueTerm, true⟩
      let law := Formula.por (.pequal x nilTerm) template.claim
      let (theoremIndex, nodes) := theoremInstance nodes law [("X", hyp.lhs)]
      let (cut, nodes) := appendNode nodes .cut (.por forward.claim p) [theoremIndex, negative]
      appendNode nodes .commuteOr (.por p forward.claim) [cut]
    | _ =>
      let (negative, nodes) := refuteNegation h forward.relation nodes
      let (swap, nodes) := appendNode nodes .commuteOr (.por p (literal forward.relation)) [negative]
      let method := if ends.iffMode then "BUILD.DISJOINED-IFF-T-FROM-NOT-NIL"
        else "BUILD.DISJOINED-EQUAL-T-FROM-NOT-NIL"
      step nodes method (.por p forward.claim) [swap]
  if hyp.lhs == ends.lhs then return (proved, nodes)
  let method := if ends.iffMode then "BUILD.DISJOINED-COMMUTE-IFF" else "BUILD.DISJOINED-COMMUTE-EQUAL"
  return step nodes method (.por p ends.claim) [proved]

private def widen (arity : String → Nat → Bool) (box : Hypbox) (hyp : Hypothesis)
    (ends : Endpoints) (proof : Nat) (nodes : Nodes) : Option (Nat × Nodes) := do
  let terms := if hyp.inLeft then box.left else box.right
  let lits := terms.map literal
  let side ← disjoin lits
  let (proof, nodes) ← Level3.Variadic.lower .multiAssocExpansion arity
    (.por side ends.claim) [proof] (.formulas lits) nodes
  let other := if hyp.inLeft then box.right else box.left
  match disjoin (other.map literal) with
  | none => return (proof, nodes)
  | some other =>
    let (proof, nodes) := if hyp.inLeft then
      step nodes "BUILD.DISJOINED-LEFT-EXPANSION" (.por side (.por other ends.claim)) [proof]
    else appendNode nodes .expansion (.por other (.por side ends.claim)) [proof]
    let combined := if hyp.inLeft then .por side other else .por other side
    return appendNode nodes .associativity (.por combined ends.claim) [proof]

private def weaken (box : Formula) (targetIff : Bool) (ends : Endpoints) (proof : Nat)
    (nodes : Nodes) : Nat × Nodes :=
  if targetIff && !ends.iffMode then
    step nodes "BUILD.DISJOINED-IFF-FROM-EQUAL" (.por box { ends with iffMode := true }.claim) [proof]
  else (proof, nodes)

private def swap (box : Formula) (ends : Endpoints) (proof : Nat) (nodes : Nodes) : Nat × Nodes :=
  let method := if ends.iffMode then "BUILD.DISJOINED-COMMUTE-IFF" else "BUILD.DISJOINED-COMMUTE-EQUAL"
  step nodes method (.por box ends.flipped.claim) [proof]

private def transMatches (kind : Kind) (out a b : Endpoints) : Bool :=
  (out.iffMode || (!a.iffMode && !b.iffMode)) &&
  match kind with
  | .trans1 => out.lhs == a.lhs && a.rhs == b.lhs && out.rhs == b.rhs
  | .trans2 => out.lhs == a.rhs && a.lhs == b.lhs && out.rhs == b.rhs
  | .trans3 => out.lhs == a.lhs && a.rhs == b.rhs && out.rhs == b.lhs
  | _ => false

private def compile (arity : String → Nat → Bool) (box : Hypbox) (hyps : Formula)
    (trace : Trace) (nodes : Nodes) : Option (Nat × Nodes) := do
  let .node kind ends children proper := trace
  if !termLess ends.lhs ends.rhs || !ends.wellFormed arity then none
  else match kind, children with
    | .weakening, [child] => do
      if !ends.iffMode || ends.lhs != child.ends.lhs || ends.rhs != child.ends.rhs then none
      else
        let (proof, nodes) ← compile arity box hyps child nodes
        pure (weaken hyps true child.ends proof nodes)
    | .trans1, [first, second] | .trans2, [first, second] | .trans3, [first, second] => do
      if !transMatches kind ends first.ends second.ends then none
      else
        let (a, nodes) ← compile arity box hyps first nodes
        let (b, nodes) ← compile arity box hyps second nodes
        let (a, nodes) := weaken hyps ends.iffMode first.ends a nodes
        let (b, nodes) := weaken hyps ends.iffMode second.ends b nodes
        let (a, nodes) := if kind == .trans2 then
          swap hyps { first.ends with iffMode := ends.iffMode } a nodes else (a, nodes)
        let (b, nodes) := if kind == .trans3 then
          swap hyps { second.ends with iffMode := ends.iffMode } b nodes else (b, nodes)
        let method := if ends.iffMode then "BUILD.DISJOINED-TRANSITIVITY-OF-IFF"
          else "BUILD.DISJOINED-TRANSITIVITY-OF-EQUAL"
        pure (step nodes method (.por hyps ends.claim) [a, b])
    | _, [] =>
      if !proper then none
      else
        let hyp ← (box.left.findSome? (kind.hypothesis ends true)).or
          (box.right.findSome? (kind.hypothesis ends false))
        let (proof, nodes) := direct kind hyp ends nodes
        widen arity box hyp ends proof nodes
    | _, _ => none
termination_by structural trace

private def refutation (ends : Endpoints) (nodes : Nodes) : Option (Nat × Nodes) := do
  let lhs := ends.lhs
  let rhs := ends.rhs
  let rel := ends.relation
  let neg := Formula.pnot ends.claim
  if ends.iffMode && lhs == nilTerm && rhs == trueTerm then
    return appendNode nodes .theorem neg []
  if !ends.iffMode && isConstant lhs && isConstant rhs && lhs != rhs then
    let (evaluated, nodes) := appendNode nodes .baseEval (.pequal rel nilTerm) []
    return step nodes "BUILD.NOT-T-FROM-NIL" neg [evaluated]
  if negativeGuts rhs != some lhs then none
  else
    let x := Term.var "X"
    let normal := Formula.pequal rhs (notTerm lhs)
    let (normalProof, nodes) := step nodes "CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR" normal []
    if ends.iffMode then
      let reduced := applyTerm "IFF" [notTerm lhs, lhs]
      let reverse := applyTerm "IFF" [rhs, lhs]
      let (function, nodes) := appendNode nodes .functionalEquality
        (.por (.pnot normal) (.por (.pnot (.pequal lhs lhs)) (.pequal reverse reduced))) []
      let (half, nodes) := step nodes "BUILD.MODUS-PONENS"
        (.por (.pnot (.pequal lhs lhs)) (.pequal reverse reduced)) [normalProof, function]
      let (refl, nodes) := step nodes "BUILD.REFLEXIVITY" (.pequal lhs lhs) []
      let (paired, nodes) := step nodes "BUILD.MODUS-PONENS" (.pequal reverse reduced) [refl, half]
      let formula := Formula.pequal (applyTerm "IFF" [notTerm x, x]) nilTerm
      let (law, nodes) := theoremInstance nodes formula [("X", lhs)]
      let (reducedProof, nodes) := step nodes "BUILD.TRANSITIVITY-OF-PEQUAL"
        (.pequal reverse nilTerm) [paired, law]
      let y := Term.var "Y"
      let symmetry := Formula.pequal (applyTerm "IFF" [x, y]) (applyTerm "IFF" [y, x])
      let (sym, nodes) := theoremInstance nodes symmetry [("X", lhs), ("Y", rhs)]
      let (evaluated, nodes) := step nodes "BUILD.TRANSITIVITY-OF-PEQUAL"
        (.pequal rel nilTerm) [sym, reducedProof]
      return step nodes "BUILD.NOT-T-FROM-NIL" neg [evaluated]
    else
      let formula := Formula.pnot (.pequal (notTerm x) x)
      let (law, nodes) := theoremInstance nodes formula [("X", lhs)]
      let (neq, nodes) := step nodes "BUILD.SUBSTITUTE-INTO-NOT-PEQUAL"
        (.pnot (.pequal rhs lhs)) [law, normalProof]
      let (sym, nodes) := step nodes "BUILD.COMMUTE-NOT-PEQUAL" (.pnot (.pequal lhs rhs)) [neq]
      let (evaluated, nodes) := step nodes "BUILD.NOT-EQUAL-FROM-NOT-PEQUAL"
        (.pequal rel nilTerm) [sym]
      return step nodes "BUILD.NOT-T-FROM-NIL" neg [evaluated]

/-- Interpret the typed certificate in its exact ordered hypbox. Every emitted
reference is checked by the existing baseline graph, including theorem leaves. -/
def lower (arity : String → Nat → Bool) (contradiction : Bool) (trace : Trace) (box : Hypbox)
    (claim : Formula) (inputs : List Nat) (nodes : Nodes) : Option (Nat × Nodes) := do
  if !inputs.isEmpty || !box.left.all (Term.wellFormed arity) ||
      !box.right.all (Term.wellFormed arity) then none
  else
    let hyps ← box.formula
    let eq := trace.ends.claim
    let expected := if contradiction then hyps else .por hyps eq
    if claim != expected then none else
      let (proof, nodes) ← compile arity box hyps trace nodes
      if !contradiction then return (proof, nodes)
      let (disproved, nodes) ← refutation trace.ends nodes
      let (swapped, nodes) := appendNode nodes .commuteOr (.por eq hyps) [proof]
      return step nodes "BUILD.MODUS-PONENS-2" hyps [disproved, swapped]

end Silmaril.Milawa.Level5.Eqtrace
