module

public import Silmaril.Logic.Milawa.Level4.Checker.Defs
public import Silmaril.Logic.Milawa.Level5.Context.Defs
public import Silmaril.Logic.Milawa.Level5.ClauseUpdate.Defs
public import Silmaril.Logic.Milawa.Level5.EqualityTrace.Defs
public import Silmaril.Logic.Milawa.Level5.Lambda.Defs

/-! The 25 new Level 5 dispatcher branches and the active-level proof recursion. -/

@[expose] public section

namespace Silmaril.Milawa.Level5

inductive Rule where
  | equalityTrace (contradiction : Bool)
  | clauseUpdate (kind : ClauseUpdate.Kind)
  | lambda (disjoined : Bool)
  | split (withSuffix : Bool)
  | conditional (rule : Fixed.IfRule) (rel : Fixed.Relation) (disjoined : Bool)
  deriving DecidableEq, Repr

/-- The order and tags follow the pinned source dispatcher. The fallback
takes the same immediate conclusion, premises and context. -/
def dispatcher : List (String × Rule) :=
  [("RW.EQTRACE-BLDR", .equalityTrace false),
   ("RW.EQTRACE-CONTRADICTION-BLDR", .equalityTrace true),
   ("CLAUSE.UPDATE-CLAUSE-BLDR", .clauseUpdate .equal),
   ("CLAUSE.UPDATE-CLAUSE-IFF-BLDR", .clauseUpdate .iff),
   ("CLAUSE.DISJOINED-UPDATE-CLAUSE-BLDR", .clauseUpdate .disjoined),
   ("BUILD.LAMBDA-PEQUAL-BY-ARGS", .lambda false),
   ("BUILD.DISJOINED-LAMBDA-PEQUAL-BY-ARGS", .lambda true),
   ("CLAUSE.AUX-SPLIT-NEGATIVE-1-BLDR", .split true),
   ("CLAUSE.AUX-SPLIT-NEGATIVE-2-BLDR", .split false),
   ("RW.IFF-IMPLIES-EQUAL-IF-SPECIALCASE-NIL-BLDR", .conditional .nilBranch .equal false),
   ("RW.IFF-IMPLIES-IFF-IF-SPECIALCASE-NIL-BLDR", .conditional .nilBranch .iff false),
   ("RW.IFF-IMPLIES-EQUAL-IF-SPECIALCASE-T-BLDR", .conditional .trueBranch .equal false),
   ("RW.IFF-IMPLIES-IFF-IF-SPECIALCASE-T-BLDR", .conditional .trueBranch .iff false),
   ("RW.DISJOINED-IFF-IMPLIES-EQUAL-IF-SPECIALCASE-NIL-BLDR", .conditional .nilBranch .equal true),
   ("RW.DISJOINED-IFF-IMPLIES-IFF-IF-SPECIALCASE-NIL-BLDR", .conditional .nilBranch .iff true),
   ("RW.DISJOINED-IFF-IMPLIES-EQUAL-IF-SPECIALCASE-T-BLDR", .conditional .trueBranch .equal true),
   ("RW.DISJOINED-IFF-IMPLIES-IFF-IF-SPECIALCASE-T-BLDR", .conditional .trueBranch .iff true),
   ("RW.IFF-IMPLIES-EQUAL-IF-BLDR", .conditional .combined .equal false),
   ("RW.IFF-IMPLIES-IFF-IF-BLDR", .conditional .combined .iff false),
   ("RW.EQUAL-OF-IF-X-Y-Y-BLDR", .conditional .sameTarget .equal false),
   ("RW.IFF-OF-IF-X-Y-Y-BLDR", .conditional .sameTarget .iff false),
   ("RW.DISJOINED-IFF-IMPLIES-EQUAL-IF-BLDR", .conditional .combined .equal true),
   ("RW.DISJOINED-IFF-IMPLIES-IFF-IF-BLDR", .conditional .combined .iff true),
   ("RW.DISJOINED-EQUAL-OF-IF-X-Y-Y-BLDR", .conditional .sameTarget .equal true),
   ("RW.DISJOINED-IFF-OF-IF-X-Y-Y-BLDR", .conditional .sameTarget .iff true)]

def ruleOfMethod : Level1.Method → Option Rule
  | .unsupported name => dispatcher.lookup name
  | _ => none

/-- Interpret extras using the selected method's typed view. Both Level 5
payloads have a proper two-element outer tuple. -/
inductive Extras where
  | none
  | inherited (extras : Level4.Extras)
  | lambdaArgs (formals : List String) (body : Term)
  | eqtrace (trace : EqualityTrace.Trace) (box : EqualityTrace.Hypbox)

inductive Appeal where
  | node (method : Level1.Method) (claim : Formula) (children : List Appeal)
      (extras : Extras)

def Appeal.claim : Appeal → Formula
  | .node _ claim _ _ => claim

def localOk (ctx : Context) (claim : Formula) (premises : List Formula) :
    Rule → Extras → Bool
  | .equalityTrace contradiction, .eqtrace trace box =>
    EqualityTrace.sourceOk ctx contradiction claim premises trace box
  | .clauseUpdate kind, .none => ClauseUpdate.sourceOk kind claim premises
  | .lambda disjoined, .lambdaArgs formals body =>
    Lambda.sourceOk ctx disjoined claim premises formals body
  | .split withSuffix, .none => Fixed.splitOk withSuffix claim premises
  | .conditional rule rel disjoined, .none =>
    Fixed.conditionalOk ctx rule rel disjoined claim premises
  | _, _ => false

-- The fallback uses the predecessor's one-step checker. Its children are
-- checked recursively with the active Level 5 dispatcher below.
def step (ctx : Context) (method : Level1.Method) (claim : Formula)
    (premises : List Formula) (extras : Extras) : Bool :=
  match ruleOfMethod method with
  | some r => claim.syntaxOk && localOk ctx claim premises r extras
  | none =>
    match extras with
    | .none => Level4.step ctx method claim premises .none
    | .inherited lowerExtras => Level4.step ctx method claim premises lowerExtras
    | _ => false

mutual
  def Appeal.checkTree (ctx : Context) : Appeal → Bool
    | .node method claim children extras =>
      step ctx method claim (children.map Appeal.claim) extras && checkForest ctx children

  def Appeal.checkForest (ctx : Context) : List Appeal → Bool
    | [] => true
    | first :: rest => first.checkTree ctx && checkForest ctx rest
end

def level : Level Appeal where
  check ctx appeal :=
    if checkContext ctx && appeal.checkTree ctx then some appeal.claim else none

end Silmaril.Milawa.Level5
