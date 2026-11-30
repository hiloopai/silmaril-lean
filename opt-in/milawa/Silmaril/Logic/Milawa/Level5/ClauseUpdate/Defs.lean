module

public import Silmaril.Logic.Milawa.Level4.Gates.Defs

public section

namespace Silmaril.Milawa.Level5.ClauseUpdate

open Level2 (DagNode)
open Level3 (Nodes appendNode)
open Level4 (nilTerm trueTerm)

inductive Kind where
  | pequal | iff | disjoined
  deriving DecidableEq

def variant : String → Option Kind
  | "CLAUSE.UPDATE-CLAUSE-BLDR" => some .pequal
  | "CLAUSE.UPDATE-CLAUSE-IFF-BLDR" => some .iff
  | "CLAUSE.DISJOINED-UPDATE-CLAUSE-BLDR" => some .disjoined
  | _ => none

def literal (term : Term) : Formula := .pnot (.pequal term nilTerm)

def disjoin : List Formula → Option Formula
  | [] => none
  | f :: fs => some ((disjoin fs).elim f (.por f))

def wrap (preceding : Option Formula) (claim : Formula) : Formula :=
  preceding.elim claim (fun p => .por p claim)

private def prepend (preceding : Option Formula) (item : Formula) : Formula :=
  preceding.elim item (fun p => .por item p)

private def combine (p q : Option Formula) : Option Formula :=
  match p, q with
  | none, x | x, none => x
  | some p, some q => some (.por p q)

private def strip (preceding : Option Formula) (claim : Formula) : Option Formula :=
  match preceding, claim with
  | none, claim => some claim
  | some p, .por q claim => if p == q then some claim else none
  | _, _ => none

private structure Update where
  before : Term
  after : Term
  relation : Formula

private def readUpdate (kind : Kind) (preceding : Option Formula) (input : Formula) :
    Option Update := do
  let relation ← strip preceding input
  match kind, relation with
  | .iff, .pequal (.call "IFF" (.cons a (.cons b .nil))) value =>
    if value == trueTerm then some ⟨b, a, relation⟩ else none
  | .pequal, .pequal a b | .disjoined, .pequal a b => some ⟨b, a, relation⟩
  | _, _ => none

private structure Plan where
  common : Option Formula
  updates : List Update

/-- The source checks a nonempty ordered list of oriented atomic equalities.
The disjoined variant reads the common left disjunct from the clause premise. -/
private def plan (kind : Kind) (claim base : Formula) (relations : List Formula) : Option Plan := do
  let common ← if kind == .disjoined then
    match base with
    | .por p _ => some (some p)
    | _ => none
    else some none
  let updates ← relations.mapM (readUpdate kind common)
  let before ← disjoin (updates.map (fun u => literal u.before))
  let after ← disjoin (updates.map (fun u => literal u.after))
  if base == wrap common before && claim == wrap common after then some ⟨common, updates⟩
  else none

def guard (kind : Kind) (claim : Formula) (inputs : List Formula) : Bool :=
  match inputs with
  | base :: relations => (plan kind claim base relations).isSome
  | [] => false

private def step (nodes : Nodes) (name : String) (claim : Formula) (inputs : List Nat) :
    Nat × Nodes :=
  appendNode nodes (.unsupported name) claim inputs

/-- Put the literal being replaced on the far right of one disjunct. -/
private def focus (preceding tail : Option Formula) (old : Formula) (proof : Nat) (nodes : Nodes) :
    Nat × Nodes :=
  match preceding, tail with
  | some p, some q =>
    let (proof, nodes) := appendNode nodes .associativity (.por (.por p old) q) [proof]
    let (proof, nodes) := appendNode nodes .commuteOr (.por q (.por p old)) [proof]
    appendNode nodes .associativity (.por (.por q p) old) [proof]
  | none, some q => appendNode nodes .commuteOr (.por q old) [proof]
  | _, none => (proof, nodes)

/-- Extend the equality's exact disjunct to match the focused clause. -/
private def liftRelation (common done tail : Option Formula) (relation : Formula)
    (proof : Nat) (nodes : Nodes) : Nat × Nodes :=
  let preceding := combine common done
  let (proof, nodes) := match common, done with
    | some p, some d =>
      let (proof, nodes) := step nodes "BUILD.DISJOINED-LEFT-EXPANSION" (.por p (.por d relation)) [proof]
      appendNode nodes .associativity (.por (.por p d) relation) [proof]
    | none, some d => appendNode nodes .expansion (.por d relation) [proof]
    | _, none => (proof, nodes)
  match tail, preceding with
  | some q, some p =>
    let (proof, nodes) := appendNode nodes .expansion (.por q (.por p relation)) [proof]
    appendNode nodes .associativity (.por (.por q p) relation) [proof]
  | some q, none => appendNode nodes .expansion (.por q relation) [proof]
  | none, _ => (proof, nodes)

/-- Append the new literal to the checked preceding, keeping the untouched tail
and the optional common disjunct in their original order. -/
private def unfocus (common done tail : Option Formula) (new : Formula) (proof : Nat)
    (nodes : Nodes) : Nat × Nodes :=
  let preceding := combine common done
  let accumulated := wrap done new
  match preceding, tail with
  | some p, some q =>
    let (proof, nodes) := step nodes "BUILD.RIGHT-ASSOCIATIVITY" (.por q (.por p new)) [proof]
    let (proof, nodes) := match common, done with
      | some c, some _ =>
        step nodes "BUILD.DISJOINED-RIGHT-ASSOCIATIVITY" (.por q (.por c accumulated)) [proof]
      | _, _ => (proof, nodes)
    appendNode nodes .commuteOr (.por (wrap common accumulated) q) [proof]
  | none, some q => appendNode nodes .commuteOr (.por new q) [proof]
  | _, none =>
    match common, done with
    | some c, some _ => step nodes "BUILD.RIGHT-ASSOCIATIVITY" (.por c accumulated) [proof]
    | _, _ => (proof, nodes)

private def substituteName (kind : Kind) (disjoined : Bool) : String :=
  match kind, disjoined with
  | .iff, false => "CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR"
  | .iff, true => "CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR"
  | _, false => "BUILD.SUBSTITUTE-INTO-NOT-PEQUAL"
  | _, true => "BUILD.DISJOINED-SUBSTITUTE-INTO-NOT-PEQUAL"

private def associateRight (common : Option Formula) :
    Nat → Formula → Nat → Nodes → Nat × Nodes
  | fuel + 1, .por (.por p q) r, proof, nodes =>
    let claim := Formula.por p (.por q r)
    let name := if common.isSome then "BUILD.DISJOINED-RIGHT-ASSOCIATIVITY"
      else "BUILD.RIGHT-ASSOCIATIVITY"
    let (proof, nodes) := step nodes name (wrap common claim) [proof]
    associateRight common fuel claim proof nodes
  | _, _, proof, nodes => (proof, nodes)

def lower (kind : Kind) (claim : Formula) (inputs : List Nat) (nodes : Nodes) :
    Option (Nat × Nodes) := do
  let base :: relations := inputs | none
  let baseClaim := (← nodes[base]?).conclusion
  let claims ← relations.mapM fun i => (nodes[i]?).map DagNode.conclusion
  let p ← plan kind claim baseClaim claims
  -- All relation guards have already run, and their graph nodes are still
  -- checked. An unchanged conclusion can reuse the original clause proof.
  if baseClaim == claim then return (base, nodes)
  let tails := p.updates.scanr (fun u tail => some (prepend tail (literal u.before))) none
  let mut done : Option Formula := none
  let mut proof := base
  let mut built := nodes
  for ((update, relation), tail) in (p.updates.zip relations).zip (tails.drop 1) do
    let old := literal update.before
    let new := literal update.after
    if old == new then
      -- Preserve the same grouping as a replacement, using only rotations.
      let (next, graph) := match p.common, done, tail with
        | none, some d, some q =>
          appendNode built .associativity (.por (.por d old) q) [proof]
        | none, _, _ => (proof, built)
        | some _, _, _ =>
          let (position, graph) := focus (combine p.common done) tail old proof built
          unfocus p.common done tail old position graph
      proof := next
      built := graph
    else
      let focusPrefix := combine tail (combine p.common done)
      let (position, graph) := focus (combine p.common done) tail old proof built
      let (equality, graph) := liftRelation p.common done tail update.relation relation graph
      let (changed, graph) := step graph (substituteName kind focusPrefix.isSome)
        (wrap focusPrefix new) [position, equality]
      let (next, graph) := unfocus p.common done tail new changed graph
      proof := next
      built := graph
    done := some (wrap done new)
  let accumulated ← done
  return associateRight p.common p.updates.length accumulated proof built

end Silmaril.Milawa.Level5.ClauseUpdate
