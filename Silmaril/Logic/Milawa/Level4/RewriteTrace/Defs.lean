module

public import Silmaril.Logic.Milawa.Level4.IffLiteral.Defs
public import Silmaril.Logic.Milawa.Level4.AuxSplit.Defs

/-! Typed extras and guards for the two conditional rewrite trace methods. -/

@[expose] public section

namespace Silmaril.Milawa.Level4.RewriteTrace

open Formula (pequal por pnot)
open AuxSplit (literal notTerm)

inductive ForceMode where
  | off | weak | strong

structure Hypothesis where
  term : Term
  forceMode : ForceMode := .off
  limited : Bool := false
  limit : Nat := 0

/-- Symbolic names, the hypothesis flags and the term lists are the typed
fields of the source aggregate. Syntax restrictions are syntax-checked. -/
structure Rule where
  name : String
  kind : String
  hypotheses : List Hypothesis
  equiv : String
  lhs : Term
  rhs : Term
  syntaxRestrictions : List Term := []
  critical : List Term := []

inductive Mode where
  | plain | disjoined
  deriving DecidableEq

def Mode.tag : Mode → String
  | .plain => "RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA1"
  | .disjoined => "RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA2"

/-- `none` encodes the two-field `(rule sigma)` tuple. `some p` encodes
the three-field `(p rule sigma)` tuple. -/
structure Extras where
  side : Option Formula
  rule : Rule
  sigma : Substitution

def Extras.mode (e : Extras) : Mode :=
  match e.side with
  | none => .plain
  | some _ => .disjoined

def Extras.hypotheses (e : Extras) : List Term :=
  e.rule.hypotheses.map fun h => h.term.substitute e.sigma

def under (side : Option Formula) (f : Formula) : Formula :=
  match side with
  | none => f
  | some p => por p f

def test (hyp : Term) : Formula := IffLiteral.equivalent hyp (.quote .truth)

def goal (equiv : String) (lhs rhs : Term) : Formula :=
  literal (.call equiv (.cons lhs (.cons rhs .nil)))

def hypothesesChain (hypotheses : List Term) (claim : Formula) : Formula :=
  hypotheses.foldr (fun t f => por (literal (notTerm t)) f) claim

def Rule.formula (r : Rule) : Formula :=
  hypothesesChain (r.hypotheses.map Hypothesis.term) (goal r.equiv r.lhs r.rhs)

def Extras.goal (e : Extras) : Formula :=
  RewriteTrace.goal e.rule.equiv (e.rule.lhs.substitute e.sigma) (e.rule.rhs.substitute e.sigma)

abbrev termOk (ctx : Context) (t : Term) : Bool :=
  t.wellFormed ctx.hasArity (fun _ => true)

def prefixOk (ctx : Context) (side : Option Formula) : Bool :=
  match side with
  | none => true
  | some p => p.wellFormed ctx.hasArity

def Rule.check (ctx : Context) (r : Rule) : Bool :=
  functionName r.equiv && ctx.hasArity r.equiv 2 && termOk ctx r.lhs && termOk ctx r.rhs &&
  r.hypotheses.all (fun h => termOk ctx h.term) && r.syntaxRestrictions.all Term.syntaxOk &&
  r.critical.all (termOk ctx)

def sigmaOk (ctx : Context) (s : Substitution) : Bool :=
  s.all (fun (name, term) => variableName name && termOk ctx term)

/-- This guard consults the live theorem table for the *unsubstituted* rule
clause. Its ordered child check preserves repeated hypotheses. -/
def sourceOk (ctx : Context) (mode : Mode) (claim : Formula) (premises : List Formula)
    (extras : Option Extras) : Bool :=
  match extras with
  | none => false
  | some e =>
    decide (mode = e.mode) && prefixOk ctx e.side && e.rule.check ctx &&
    decide (e.rule.formula ∈ ctx.theorems) && sigmaOk ctx e.sigma &&
    decide (premises = e.hypotheses.map (fun h => under e.side (test h))) &&
    decide (claim = under e.side e.goal)

structure Rule.TypedGuard (ctx : Context) (r : Rule) : Prop where
  equivName : functionName r.equiv = true
  equivArity : ctx.arities.lookup r.equiv = some 2
  lhs : termOk ctx r.lhs = true
  rhs : termOk ctx r.rhs = true
  hypotheses : ∀ h ∈ r.hypotheses, termOk ctx h.term = true
  syntaxChecked : ∀ t ∈ r.syntaxRestrictions, t.syntaxOk = true
  critical : ∀ t ∈ r.critical, termOk ctx t = true

def SourceGuard (ctx : Context) (mode : Mode) (claim : Formula) (premises : List Formula)
    (extras : Option Extras) : Prop :=
  ∃ e, extras = some e ∧ mode = e.mode ∧
    (∀ p, e.side = some p → p.wellFormed ctx.hasArity = true) ∧
    e.rule.TypedGuard ctx ∧ e.rule.formula ∈ ctx.theorems ∧
    (∀ binding ∈ e.sigma, variableName binding.1 = true ∧ termOk ctx binding.2 = true) ∧
    premises = e.hypotheses.map (fun h => under e.side (test h)) ∧ claim = under e.side e.goal

end Silmaril.Milawa.Level4.RewriteTrace
