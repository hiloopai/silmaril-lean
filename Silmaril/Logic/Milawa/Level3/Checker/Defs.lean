module

public import Silmaril.Logic.Milawa.Level3.Fixed.Rules.Defs
public import Silmaril.Logic.Milawa.Level3.Variadic.Defs

@[expose] public section

namespace Silmaril.Milawa.Level3

/-- All additional clauses in the order of the pinned Level 3 dispatcher. -/
def dispatcher : List String :=
  ["BUILD.MODUS-PONENS-LIST",
   "BUILD.DISJOINED-MODUS-PONENS-LIST",
   "BUILD.GENERIC-SUBSET",
   "BUILD.MULTI-ASSOC-EXPANSION",
   "CLAUSE.AUX-DISJOINED-UPDATE-CLAUSE-TWIDDLE",
   "BUILD.REFLEXIVITY",
   "BUILD.COMMUTE-PEQUAL",
   "BUILD.DISJOINED-COMMUTE-PEQUAL",
   "BUILD.COMMUTE-NOT-PEQUAL",
   "BUILD.DISJOINED-COMMUTE-NOT-PEQUAL",
   "BUILD.SUBSTITUTE-INTO-NOT-PEQUAL",
   "BUILD.DISJOINED-SUBSTITUTE-INTO-NOT-PEQUAL",
   "BUILD.TRANSITIVITY-OF-PEQUAL",
   "BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL",
   "BUILD.NOT-NIL-FROM-T",
   "BUILD.DISJOINED-NOT-NIL-FROM-T",
   "BUILD.NOT-T-FROM-NIL",
   "BUILD.DISJOINED-NOT-T-FROM-NIL",
   "BUILD.EQUAL-REFLEXIVITY",
   "BUILD.EQUAL-T-FROM-NOT-NIL",
   "BUILD.DISJOINED-EQUAL-T-FROM-NOT-NIL",
   "BUILD.EQUAL-NIL-FROM-NOT-T",
   "BUILD.DISJOINED-EQUAL-NIL-FROM-NOT-T",
   "BUILD.PEQUAL-FROM-EQUAL",
   "BUILD.DISJOINED-PEQUAL-FROM-EQUAL",
   "BUILD.NOT-EQUAL-FROM-NOT-PEQUAL",
   "BUILD.DISJOINED-NOT-EQUAL-FROM-NOT-PEQUAL",
   "BUILD.COMMUTE-EQUAL",
   "BUILD.DISJOINED-COMMUTE-EQUAL",
   "BUILD.EQUAL-FROM-PEQUAL",
   "BUILD.DISJOINED-EQUAL-FROM-PEQUAL",
   "BUILD.NOT-PEQUAL-FROM-NOT-EQUAL",
   "BUILD.DISJOINED-NOT-PEQUAL-FROM-NOT-EQUAL",
   "BUILD.TRANSITIVITY-OF-EQUAL",
   "BUILD.DISJOINED-TRANSITIVITY-OF-EQUAL",
   "BUILD.NOT-PEQUAL-CONSTANTS",
   "BUILD.IF-WHEN-NOT-NIL",
   "BUILD.IF-WHEN-NIL",
   "BUILD.IFF-T-FROM-NOT-PEQUAL-NIL",
   "BUILD.DISJOINED-IFF-T-FROM-NOT-PEQUAL-NIL",
   "BUILD.NOT-PEQUAL-NIL-FROM-IFF-T",
   "BUILD.DISJOINED-NOT-PEQUAL-NIL-FROM-IFF-T",
   "BUILD.IFF-T-FROM-NOT-NIL",
   "BUILD.DISJOINED-IFF-T-FROM-NOT-NIL",
   "BUILD.IFF-REFLEXIVITY",
   "BUILD.COMMUTE-IFF",
   "BUILD.DISJOINED-COMMUTE-IFF",
   "BUILD.TRANSITIVITY-OF-IFF",
   "BUILD.DISJOINED-TRANSITIVITY-OF-IFF",
   "BUILD.IFF-FROM-PEQUAL",
   "BUILD.DISJOINED-IFF-FROM-PEQUAL",
   "BUILD.IFF-FROM-EQUAL",
   "BUILD.DISJOINED-IFF-FROM-EQUAL",
   "BUILD.DISJOINED-NEGATIVE-LIT-FROM-PEQUAL-NIL",
   "BUILD.DISJOINED-PEQUAL-NIL-FROM-NEGATIVE-LIT",
   "BUILD.DISJOINED-IFF-WHEN-NOT-NIL"]

/-- The fixed builder catalog also contains private helper recipes. Only the
exact dispatcher tags are eligible for one-node checks. -/
def fixedRuleFor (tag : String) : Option Fixed.Schema :=
  if dispatcher.contains tag then Fixed.schemas.find? (fun r => r.name == tag) else none

/-- The local step check uses the current context and ordered immediate child
conclusions. The wrapper checks the context-wide obligations at its entry point. -/
def step (ctx : Context) (method : Level1.Method) (claim : Formula)
    (premises : List Formula) (extras : Extras) : Bool :=
  let fallback := match extras with
    | .inherited lower => Level2.step ctx method claim premises lower
    | _ => false
  match method with
  | .unsupported tag =>
    match Variadic.ofName tag with
    | some rule => claim.syntaxOk && Variadic.check ctx rule claim premises extras
    | none => match fixedRuleFor tag with
      | some rule => claim.syntaxOk && rule.check ctx tag claim premises extras
      | none => fallback
  | _ => fallback

/-- The source one-node contract, with the exported lower step as fallback. -/
def SourceStep (ctx : Context) (method : Level1.Method) (claim : Formula)
    (premises : List Formula) (extras : Extras) : Prop :=
  let fallback := match extras with
    | .inherited lower => Level2.step ctx method claim premises lower = true
    | _ => False
  match method with
  | .unsupported tag =>
    match Variadic.ofName tag with
    | some rule => claim.syntaxOk = true ∧ Variadic.SourceAccepts ctx rule claim premises extras
    | none => match fixedRuleFor tag with
      | some rule => claim.syntaxOk = true ∧ rule.SourceAccepts ctx tag claim premises extras
      | none => fallback
  | _ => fallback

/-- The source proof flag checks all nodes, including the children of a fallback step. -/
inductive SourceTree (ctx : Context) : Appeal → Prop where
  | node {method : Level1.Method} {claim : Formula} {extras : Extras} {children : List Appeal} :
      SourceStep ctx method claim (children.map Appeal.claim) extras →
      (∀ child ∈ children, SourceTree ctx child) → SourceTree ctx (.node method claim children extras)

mutual
  def checkTree (ctx : Context) : Appeal → Bool
    | .node method claim children extras =>
      step ctx method claim (children.map Appeal.claim) extras && checkForest ctx children

  def checkForest (ctx : Context) : List Appeal → Bool
    | [] => true
    | proof :: proofs => checkTree ctx proof && checkForest ctx proofs
end

def level : Level Appeal where
  check ctx appeal :=
    if checkContext ctx && checkTree ctx appeal then some appeal.claim else none

end Silmaril.Milawa.Level3
