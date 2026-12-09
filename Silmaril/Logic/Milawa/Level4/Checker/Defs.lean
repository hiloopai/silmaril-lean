module

public import Silmaril.Logic.Milawa.Level3.Checker.Defs
public import Silmaril.Logic.Milawa.Level4.Defs
public import Silmaril.Logic.Milawa.Level4.AuxSplit.Defs
public import Silmaril.Logic.Milawa.Level4.ReplaceLiteral.Defs
public import Silmaril.Logic.Milawa.Level4.SplitExtensions.Defs
public import Silmaril.Logic.Milawa.Level4.IffLiteral.Defs
public import Silmaril.Logic.Milawa.Level4.NegativeTerm.Defs
public import Silmaril.Logic.Milawa.Level4.CCStepLemmas.Defs
public import Silmaril.Logic.Milawa.Level4.EvalLemmas.Defs
public import Silmaril.Logic.Milawa.Level4.ObviousTerm.Defs
public import Silmaril.Logic.Milawa.Level4.FactorLemmas.Defs
public import Silmaril.Logic.Milawa.Level4.NamedCongruence.Defs
public import Silmaril.Logic.Milawa.Level4.FormulaFromClause.Defs

@[expose] public section

namespace Silmaril.Milawa.Level4

inductive Route where
  | auxSplit | replaceLiteral | cutoff | caseSplit
  | splitExtension (rule : SplitExtensions.Rule)
  | iffLiteral | negativeTerm | ccstep | evalLemma | obviousTerm
  | rewriteTrace (mode : RewriteTrace.Mode)
  | factor | congruence | formulaFromClause | inherited
  deriving DecidableEq

/-- The 34 active Level 4 source arms, in dispatcher order. -/
def dispatch : List (String × Route) :=
  [ ("CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR", .iffLiteral)
  , ("CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR", .iffLiteral)
  , ("CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR", .negativeTerm)
  , ("CLAUSE.STANDARDIZE-DOUBLE-NEGATIVE-TERM-BLDR", .negativeTerm)
  , (SplitExtensions.Rule.doubleNegateOne.tag, .splitExtension .doubleNegateOne)
  , (SplitExtensions.Rule.doubleNegateTwo.tag, .splitExtension .doubleNegateTwo)
  , ("CLAUSE.AUX-SPLIT-POSITIVE-BLDR", .auxSplit)
  , (SplitExtensions.Rule.positiveOne.tag, .splitExtension .positiveOne)
  , ("CLAUSE.AUX-SPLIT-POSITIVE-2-BLDR", .auxSplit)
  , ("CLAUSE.AUX-SPLIT-NEGATIVE-BLDR", .auxSplit)
  , ("CLAUSE.DISJOINED-AUX-SPLIT-NEGATIVE-BLDR", .auxSplit)
  , ("CLAUSE.AUX-SPLIT-DEFAULT-1-BLDR", .replaceLiteral)
  , ("CLAUSE.AUX-SPLIT-DEFAULT-2-BLDR", .replaceLiteral)
  , (LimsplitCutoff.methodName, .cutoff)
  , (CaseSplit.plainName, .caseSplit)
  , (CaseSplit.disjoinedName, .caseSplit)
  , ("CLAUSE.AUX-UPDATE-CLAUSE-LEMMA1-BLDR", .replaceLiteral)
  , ("CLAUSE.AUX-UPDATE-CLAUSE-LEMMA2-BLDR", .replaceLiteral)
  , ("CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA1-BLDR", .iffLiteral)
  , ("CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA2-BLDR", .iffLiteral)
  , ("RW.CCSTEP-LEMMA-1", .ccstep)
  , ("RW.CCSTEP-LEMMA-2", .ccstep)
  , ("RW.CCSTEP-LEMMA-3", .ccstep)
  , ("RW.CCSTEP-LEMMA-4", .ccstep)
  , ("CLAUSE.OBVIOUS-TERM-BLDR", .obviousTerm)
  , ("EVAL-LEMMA-1-BLDR", .evalLemma)
  , ("EVAL-LEMMA-2-BLDR", .evalLemma)
  , (RewriteTrace.Mode.plain.tag, .rewriteTrace .plain)
  , (RewriteTrace.Mode.disjoined.tag, .rewriteTrace .disjoined)
  , ("CLAUSE.FACTOR-BLDR-LEMMA-1", .factor)
  , ("CLAUSE.FACTOR-BLDR-LEMMA-2", .factor)
  , ("BUILD.EQUAL-BY-ARGS", .congruence)
  , ("BUILD.DISJOINED-EQUAL-BY-ARGS", .congruence)
  , ("CLAUSE.PROVE-ARBITRARY-FORMULA-FROM-ITS-CLAUSE", .formulaFromClause) ]

def methodTag : Level1.Method → String
  | .unsupported tag => tag
  | _ => ""

def route (method : Level1.Method) : Route :=
  (dispatch.lookup (methodTag method)).getD .inherited

/-- A node checks its own rule using only its immediate child conclusions.
Delegation calls the landed Level 3 local step in the unchanged context. -/
def step (ctx : Context) (method : Level1.Method) (claim : Formula)
    (premises : List Formula) (extras : Extras) : Bool :=
  let tag := methodTag method
  match route method with
  | .auxSplit => claim.syntaxOk && AuxSplit.sourceOk tag claim premises extras.isNil
  | .replaceLiteral => claim.syntaxOk && ReplaceLiteral.sourceOk tag claim premises extras.isNil
  | .caseSplit => claim.syntaxOk && CaseSplit.sourceOk tag claim premises extras.isNil
  | .cutoff => claim.syntaxOk && LimsplitCutoff.sourceOk ⟨tag, claim, premises, extras.cutoff⟩
  | .splitExtension rule => claim.syntaxOk && SplitExtensions.sourceOk rule claim premises extras.isNil
  | .iffLiteral => claim.syntaxOk && IffLiteral.sourceOk tag claim premises extras.isNil
  | .negativeTerm => claim.syntaxOk && NegativeTerm.sourceOk ctx tag claim premises extras.isNil
  | .ccstep => claim.syntaxOk && CCStepLemmas.sourceOk tag claim premises extras.isNil
  | .evalLemma => claim.syntaxOk && EvalLemmas.sourceOk ctx tag claim premises extras.isNil
  | .obviousTerm => claim.syntaxOk && ObviousTerm.sourceOk ctx tag claim premises extras.isNil
  | .rewriteTrace mode => claim.syntaxOk && RewriteTrace.sourceOk ctx mode claim premises extras.trace
  | .factor => claim.syntaxOk && FactorLemmas.sourceOk ctx tag claim premises extras.isNil
  | .congruence => claim.syntaxOk && NamedCongruence.sourceOk ctx tag claim premises extras.isNil
  | .formulaFromClause => claim.syntaxOk && FormulaFromClause.sourceOk tag claim premises extras.isNil
  | .inherited => match extras with
    | .inherited lower => Level3.step ctx method claim premises lower
    | _ => false

/-- Typed source conditions for the Level 4 arms and the Level 3 fallback. -/
def SourceStep (ctx : Context) (method : Level1.Method) (claim : Formula)
    (premises : List Formula) (extras : Extras) : Prop :=
  let tag := methodTag method
  match route method with
  | .auxSplit => claim.syntaxOk = true ∧ AuxSplit.SourceGuard tag claim premises extras.isNil
  | .replaceLiteral => claim.syntaxOk = true ∧ ReplaceLiteral.SourceGuard tag claim premises extras.isNil
  | .caseSplit => claim.syntaxOk = true ∧ CaseSplit.SourceGuard tag claim premises extras.isNil
  | .cutoff => claim.syntaxOk = true ∧ LimsplitCutoff.SourceGuard ⟨tag, claim, premises, extras.cutoff⟩
  | .splitExtension rule =>
    claim.syntaxOk = true ∧ SplitExtensions.SourceGuard rule claim premises extras.isNil
  | .iffLiteral => claim.syntaxOk = true ∧ IffLiteral.SourceGuard tag claim premises extras.isNil
  | .negativeTerm => claim.syntaxOk = true ∧ NegativeTerm.SourceGuard ctx tag claim premises extras.isNil
  | .ccstep => claim.syntaxOk = true ∧ CCStepLemmas.SourceGuard tag claim premises extras.isNil
  | .evalLemma => claim.syntaxOk = true ∧ EvalLemmas.SourceGuard ctx tag claim premises extras.isNil
  | .obviousTerm => claim.syntaxOk = true ∧ ObviousTerm.SourceGuard ctx tag claim premises extras.isNil
  | .rewriteTrace mode =>
    claim.syntaxOk = true ∧ RewriteTrace.SourceGuard ctx mode claim premises extras.trace
  | .factor => claim.syntaxOk = true ∧ FactorLemmas.SourceGuard ctx tag claim premises extras.isNil
  | .congruence => claim.syntaxOk = true ∧ NamedCongruence.SourceGuard ctx tag claim premises extras.isNil
  | .formulaFromClause =>
    claim.syntaxOk = true ∧ FormulaFromClause.SourceGuard tag claim premises extras.isNil
  | .inherited => match extras with
    | .inherited lower => Level3.SourceStep ctx method claim premises lower
    | _ => False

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

/-- The context gate runs at entry. Recursive calls use Level 4 for every child. -/
def level : Level Appeal where
  check ctx appeal :=
    if checkContext ctx && checkTree ctx appeal then some appeal.claim else none

end Silmaril.Milawa.Level4
