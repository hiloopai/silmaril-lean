module

public import Silmaril.Logic.Milawa.Level3.Schema.Defs
public import Silmaril.Logic.Milawa.RewriteTrace.Defs
public import Silmaril.Logic.Milawa.Level5.EqualityTrace.Syntax

public section

namespace Silmaril.Milawa.Level3

inductive Extra where
  | none
  | formulas (entries : List Formula)
  | subset (smaller larger : List Formula)
  | rewrite (trace : RewriteTrace)
  | lambdaArgs (formals : List String) (body : Term)
  | equalityTrace (trace : Level5.Eqtrace.Trace) (box : Level5.Eqtrace.Hypbox)

inductive Variadic where
  | modusPonensList
  | disjoinedModusPonensList
  | genericSubset
  | multiAssocExpansion
  deriving DecidableEq

def variadic : String → Option Variadic
  | "BUILD.MODUS-PONENS-LIST" => some .modusPonensList
  | "BUILD.DISJOINED-MODUS-PONENS-LIST" => some .disjoinedModusPonensList
  | "BUILD.GENERIC-SUBSET" => some .genericSubset
  | "BUILD.MULTI-ASSOC-EXPANSION" => some .multiAssocExpansion
  | _ => none

private def disjoin : List Formula → Option Formula
  | [] => none
  | f :: fs => some ((disjoin fs).elim f (.por f))

private def withPrefix (leftPrefix : Option Formula) (f : Formula) : Formula :=
  leftPrefix.elim f (fun p => .por p f)

private def removePrefix (leftPrefix : Formula) : Formula → Option Formula
  | .por p f => if p = leftPrefix then some f else none
  | _ => none

private def listInputs (leftPrefix : Option Formula) (target base : Formula) (as : List Formula) :
    Option (List Formula) := do
  let tail ← match leftPrefix with
    | none => some as
    | some p => as.mapM (removePrefix p)
  let expected := tail.foldr (fun a rest => .por (.pnot a) rest) target
  if withPrefix leftPrefix expected = base then some tail else none

/-- The typed view of the four hand-written source recognizers. Formula-list
extras preserve order, including repeated disjuncts. -/
def Variadic.guard (arity : String → Nat → Bool) (claim : Formula) (inputs : List Formula) :
    Variadic → Extra → Bool
  | .modusPonensList, .none =>
    match inputs with
    | base :: arguments => (listInputs none claim base arguments).isSome
    | [] => false
  | .disjoinedModusPonensList, .none =>
    match claim, inputs with
    | .por p target, base :: arguments => (listInputs (some p) target base arguments).isSome
    | _, _ => false
  | .genericSubset, .subset as bs =>
    match inputs with
    | [base] =>
      disjoin as == some base && disjoin bs == some claim &&
        as.all (fun a => bs.contains a) && bs.all (Formula.wellFormed arity)
    | _ => false
  | .multiAssocExpansion, .formulas as =>
    match inputs, disjoin as with
    | [.por a rest], some joined =>
      claim == .por joined rest && as.contains a && as.all (Formula.wellFormed arity)
    | _, _ => false
  | _, _ => false

private def modusPonensRecipe (leftPrefix : Option Formula) (target : Formula)
    (base : Nat) (sources : List Nat) (terms : List Formula) (nodes : Nodes) : Nat × Nodes := Id.run do
  let tagged := sources.zip terms
  let mut current := base
  let mut out := nodes
  let mut remaining := terms.scanr (fun a rest => .por (.pnot a) rest) target
  let method := if leftPrefix.isSome then "BUILD.DISJOINED-MODUS-PONENS" else "BUILD.MODUS-PONENS"
  for (child, _) in tagged do
    remaining := remaining.drop 1
    let tail := remaining.headD target
    let (step, after) := appendNode out (.unsupported method) (withPrefix leftPrefix tail) [child, current]
    current := step
    out := after
  return (current, out)

/-- From P ∨ a derive P ∨ disjoin(forms), locating the first exact a. -/
private def insertDisjunct (p a : Formula) (input : Nat) :
    List Formula → Nodes → Option (Nat × Nodes)
  | [], _ => none
  | head :: tail, nodes =>
    if head = a then
      match disjoin tail with
      | none => some (input, nodes)
      | some rest =>
        some (appendNode nodes (.unsupported "BUILD.DISJOINED-RIGHT-EXPANSION")
          (.por p (.por a rest)) [input])
    else do
      let (base, next) ← insertDisjunct p a input tail nodes
      let joined ← disjoin tail
      some (appendNode next (.unsupported "BUILD.DISJOINED-LEFT-EXPANSION")
        (.por p (.por head joined)) [base])

private def impliesDisjunction (a : Formula) (fs : List Formula) (nodes : Nodes) :
    Option (Nat × Nodes) :=
  let (base, next) := appendNode nodes .propositionalSchema (.por (.pnot a) a) []
  insertDisjunct (.pnot a) a base fs next

private def subsetImplication (target : Formula) (bs : List Formula) :
    List Formula → Nodes → Option (Nat × Nodes)
  | [], _ => none
  | [a], nodes => impliesDisjunction a bs nodes
  | a :: b :: tail, nodes => do
    let (left, afterLeft) ← impliesDisjunction a bs nodes
    let (right, afterRight) ← subsetImplication target bs (b :: tail) afterLeft
    let rest ← disjoin (b :: tail)
    some (appendNode afterRight (.unsupported "BUILD.MERGE-IMPLICATIONS")
      (.por (.pnot (.por a rest)) target) [left, right])

def Variadic.lower (rule : Variadic) (arity : String → Nat → Bool) (claim : Formula)
    (indices : List Nat) (extras : Extra) (nodes : Nodes) : Option (Nat × Nodes) := do
  let claims ← indices.mapM (fun i => (nodes[i]?).map Level2.DagNode.conclusion)
  if !rule.guard arity claim claims extras then none else
    match rule, claim, claims, indices, extras with
    | .modusPonensList, target, _ :: as, base :: sources, .none =>
      some (modusPonensRecipe none target base sources as nodes)
    | .disjoinedModusPonensList, .por p target, _ :: as, base :: sources, .none => do
      let terms ← as.mapM (removePrefix p)
      some (modusPonensRecipe (some p) target base sources terms nodes)
    | .genericSubset, _, [_], [base], .subset as bs => do
      let (implication, next) ← subsetImplication claim bs as nodes
      some (appendNode next (.unsupported "BUILD.MODUS-PONENS") claim [base, implication])
    | .multiAssocExpansion, .por target rest, [.por needle _], [base], .formulas as => do
      let (implication, next) ← impliesDisjunction needle as nodes
      let (cut, next) := appendNode next .cut (.por rest target) [base, implication]
      some (appendNode next .commuteOr claim [cut])
    | _, _, _, _, _ => none

end Silmaril.Milawa.Level3
