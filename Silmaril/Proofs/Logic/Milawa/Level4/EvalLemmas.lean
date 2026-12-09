module

public import Silmaril.Logic.Milawa.Level4.EvalLemmas.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.BuilderSupport
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional

public section

namespace Silmaril.Milawa.Level4.EvalLemmas.Proofs

open AuxSplit (Branches ifTerm literal)
open Formula (pequal por pnot)
open Level1 (Derives)
open Level4.Proofs.BuilderSupport
open Level4.Proofs.Propositional

private theorem condition_iff (s : Shape) : s.conditionOk = true ↔ s.Condition := by
  cases s <;> simp [Shape.conditionOk, Shape.Condition]

private theorem matchShapeEq {method : String} {value : Object} {s : Shape}
    (h : matchShape method value = some s) : method = s.method := by
  unfold matchShape at h
  split at h <;> cases h <;> rfl

theorem sourceOk_iff (ctx : Context) (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk ctx method claim premises extrasNil = true ↔ SourceGuard ctx method claim premises extrasNil := by
  constructor
  · intro ok
    obtain ⟨extra, matched⟩ := Bool.and_eq_true_iff.mp ok
    clear ok
    split at matched
    · rename_i a b c result lhs value second
      cases shape : matchShape method value with
      | none => simp [shape] at matched
      | some s =>
        simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at matched
        exact ⟨extra, s, ⟨a, b, c⟩, result, matchShapeEq shape, rfl, matched.1.1,
          matched.1.2, (condition_iff s).mp matched.2⟩
    · contradiction
  · rintro ⟨extra, s, ⟨a,b,c⟩, result, rfl, rfl, rfl, wf, cond⟩
    have condOk := (condition_iff s).mpr cond
    cases s <;>
      simp [sourceOk, matchShape, Shape.method, Shape.premises, ifTerm, Object.nil, extra,
        wf, condOk]

variable {ctx : Context}

local notation "x" => Term.var "X"
local notation "y" => Term.var "Y"
local notation "z" => Term.var "Z"
local notation "qnil" => Term.quote Object.nil

private theorem ifOk (facts : Wrapper.Facts ctx) {b : Branches}
    (wa : TermOk ctx b.test) (wb : TermOk ctx b.yes) (wc : TermOk ctx b.no) : TermOk ctx (ifTerm b) := by
  simp [TermOk, ifTerm, Term.wellFormed, Arguments.wellFormed, Arguments.length, facts.ifArity,
    functionName, wa, wb, wc]

private def branchAxiom (nilBranch : Bool) (b : Branches) : Formula :=
  if nilBranch then por (literal b.test) (pequal (ifTerm b) b.no)
  else por (pequal b.test qnil) (pequal (ifTerm b) b.yes)

private theorem branchAxiomWf (facts : Wrapper.Facts ctx) (nilBranch : Bool) {b : Branches}
    (wa : TermOk ctx b.test) (wb : TermOk ctx b.yes) (wc : TermOk ctx b.no) :
    (branchAxiom nilBranch b).wellFormed ctx.hasArity = true := by
  cases nilBranch
  · exact porOk (pequalOk wa rfl) (pequalOk (ifOk facts wa wb wc) wb)
  · exact porOk (pequalOk wa rfl) (pequalOk (ifOk facts wa wb wc) wc)

private theorem branchAxiomDerives (facts : Wrapper.Facts ctx) (nilBranch : Bool) {b : Branches}
    (wa : TermOk ctx b.test) (wb : TermOk ctx b.yes) (wc : TermOk ctx b.no) :
    Derives ctx (branchAxiom nilBranch b) := by
  let source := branchAxiom nilBranch ⟨x, y, z⟩
  have one := axiomMember facts (f := source) (by cases nilBranch <;> decide)
    (branchAxiomWf facts nilBranch (b := ⟨x, y, z⟩) rfl rfl rfl)
  let sigma : Substitution := [("X", b.test), ("Y", b.yes), ("Z", b.no)]
  have eq : source.substitute sigma = branchAxiom nilBranch b := by cases nilBranch <;> rfl
  rw [← eq]
  exact instantiate one sigma
    (by simp [sigma, substitutionOk, variableName, termSyntax wa, termSyntax wb, termSyntax wc])
    (eq ▸ branchAxiomWf facts nilBranch wa wb wc)

private theorem literalFromQuote (facts : Wrapper.Facts ctx) {t : Term} {value : Object}
    (nonNil : value ≠ .nil) (eq : Derives ctx (pequal t (.quote value))) :
    Derives ctx (literal t) := by
  have wf := (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed eq)).1
  let source := Wrapper.substituteIntoNotPequalTheorem
  have rule : Derives ctx (por (pequal (.quote value) qnil)
      (por (pnot (pequal t (.quote value))) (literal t))) :=
    instantiate (theoremMember facts (f := source) (by decide) rfl)
      [("X", .quote value), ("Y", qnil), ("Z", t)]
      (by simp [substitutionOk, variableName, termSyntax wf,
        show (Term.quote value).syntaxOk = true from rfl, show (qnil).syntaxOk = true from rfl])
      (porOk rfl (porOk (pequalOk wf rfl) (pequalOk wf rfl)))
  exact applyImplication eq (applyNegative (quoteNe facts nonNil) rule)

theorem derives {method : String} {claim : Formula} {premises : List Formula} {extrasNil : Bool}
    (facts : Wrapper.Facts ctx) (checked : sourceOk ctx method claim premises extrasNil = true)
    (children : ∀ f ∈ premises, Derives ctx f) : Derives ctx claim := by
  obtain ⟨_, s, b, result, _, rfl, rfl, unused, cond⟩ :=
    (sourceOk_iff ctx method claim premises extrasNil).mp checked
  cases s with
  | nonNil value =>
    have test := children (pequal b.test (.quote value)) (by simp [Shape.premises])
    have branch := children (pequal b.yes result) (by simp [Shape.premises])
    have wa := (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed test)).1
    have wb := (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed branch)).1
    have rewrite := applyNegative (literalFromQuote facts cond test)
      (branchAxiomDerives facts false wa wb unused)
    exact transitivity facts rewrite branch
  | nil =>
    have test := children (pequal b.test qnil) (by simp [Shape.premises])
    have branch := children (pequal b.no result) (by simp [Shape.premises])
    have wa := (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed test)).1
    have wc := (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed branch)).1
    have rewrite := applyImplication test (branchAxiomDerives facts true wa unused wc)
    exact transitivity facts rewrite branch

end Silmaril.Milawa.Level4.EvalLemmas.Proofs
