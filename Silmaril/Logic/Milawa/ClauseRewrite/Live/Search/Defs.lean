module

public import Silmaril.Logic.Milawa.Level8.RuleTrace.Fields.Defs

@[expose] public section

namespace Silmaril.Milawa.ClauseRewrite.Live

open Level8.RuleTrace (patmatch Application)

/-- The name-only symbol order of the typed object domain, as in Level 1. -/
def symbolLess (left right : String) : Bool :=
  List.lex left.toList right.toList (fun a b => decide (a.toNat < b.toNat))

/-- RW.THEORY-LOOKUP-AUX follows the tree even for an unordered valid theory. -/
def lookupRuleMap (name : String) : Theory → List (String × List Rule)
  | .empty => []
  | .node key left right buckets =>
    if symbolLess name key then lookupRuleMap name left
    else if symbolLess key name then lookupRuleMap name right
    else buckets

def ruleBucket (rules : List (String × List Rule)) (kind : String) : List Rule :=
  (rules.lookup kind).getD []

def usableEquiv (rule : Rule) (iffp : Bool) : Bool :=
  (rule.equiv == "EQUAL") || ((rule.equiv == "IFF") && iffp)

def application (box : Level8.Hypbox) (term : Term) (iffp : Bool) (rule : Rule)
    (sigma : Substitution) : Application :=
  ⟨⟨box, term, rule.rhs.substitute sigma, iffp⟩, rule, sigma⟩

/-- RW.FIND-EXTENSIONS-FOR-SIGMA-AUX conses distinct successful matches. -/
def extendSigmaAux (hyp : Term) (sigma : Substitution) :
    List Term → List Substitution → List Substitution
  | [], acc => acc
  | first :: rest, acc =>
    let next := match patmatch sigma hyp first with
      | none => acc
      | some found => if acc.contains found then acc else found :: acc
    extendSigmaAux hyp sigma rest next

def extendSigma (hyp : Term) (trueterms : List Term) (sigma : Substitution)
    (acc : List Substitution) : List Substitution :=
  let extended := extendSigmaAux hyp sigma trueterms acc
  match hyp with
  | .call name (.cons a (.cons b .nil)) =>
    if name == "EQUAL" || name == "IFF" then
      extendSigmaAux (Level8.binary name b a) sigma trueterms extended
    else extended
  | _ => extended

def extendSigmas (hyp : Term) (trueterms : List Term) :
    List Substitution → List Substitution → List Substitution
  | [], acc => acc
  | sigma :: rest, acc => extendSigmas hyp trueterms rest (extendSigma hyp trueterms sigma acc)

def criticalExtensions (trueterms : List Term) :
    List Term → List Substitution → List Substitution
  | [], sigmas => sigmas
  | hyp :: rest, sigmas =>
    let next := extendSigmas hyp trueterms sigmas []
    if next.isEmpty then [] else criticalExtensions trueterms rest next

def candidateSigmas (rule : Rule) (sigma : Substitution) (trueterms : List Term) :
    List Substitution := criticalExtensions trueterms rule.criticalHyps [sigma]

def matchSigmas (rule : Rule) (term : Term) (iffp : Bool) (trueterms : List Term) :
    List Substitution :=
  if usableEquiv rule iffp then
    (patmatch [] rule.lhs term).elim [] (fun sigma => candidateSigmas rule sigma trueterms)
  else []

def definitionFields (d : Definition) : String × List String × Term :=
  (d.name, d.formals, d.body)

/-- The shared ordered spine includes every definition, including shadowed ones. -/
def definitionSpine (world : World) (ctx : Context) : Bool :=
  world.defs.map definitionFields == ctx.definitions.map definitionFields

end Silmaril.Milawa.ClauseRewrite.Live
