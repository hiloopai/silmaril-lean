module

public import Silmaril.Logic.Milawa.Level4.AuxSplit.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional

public section

namespace Silmaril.Milawa.Level4.Proofs.ClauseRuleSupport

open Formula (pequal por pnot)
open AuxSplit (Branches ifTerm literal)
open Level4.Proofs.Propositional
open Level1 (Derives)

abbrev TermOk (ctx : Context) (t : Term) : Prop :=
  t.wellFormed ctx.hasArity (fun _ => true) = true

variable {ctx : Context}

mutual
  private theorem eraseTermArities (t : Term) (scope : String → Bool)
      (wf : t.wellFormed ctx.hasArity scope = true) :
      t.wellFormed (fun _ _ => true) scope = true := by
    cases t with
    | var _ => exact wf
    | quote _ => rfl
    | call _ as =>
      have ⟨head, args⟩ := Bool.and_eq_true_iff.mp wf
      exact Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp head).1, rfl⟩,
          eraseArgsArities as scope args⟩
    | lambda fs body as =>
      have ⟨withBody, args⟩ := Bool.and_eq_true_iff.mp wf
      have ⟨formals, bodyOk⟩ := Bool.and_eq_true_iff.mp withBody
      exact Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨formals, eraseTermArities body fs.contains bodyOk⟩,
          eraseArgsArities as scope args⟩

  private theorem eraseArgsArities (as : Arguments) (scope : String → Bool)
      (wf : as.wellFormed ctx.hasArity scope = true) :
      as.wellFormed (fun _ _ => true) scope = true := by
    cases as with
    | nil => rfl
    | cons t ts =>
      have ⟨head, tail⟩ := Bool.and_eq_true_iff.mp wf
      exact Bool.and_eq_true_iff.mpr ⟨eraseTermArities t scope head, eraseArgsArities ts scope tail⟩
end

theorem termSyntax {t : Term} (h : TermOk ctx t) : t.syntaxOk = true :=
  eraseTermArities t (fun _ => true) h

theorem formulaSyntax {f : Formula} (h : f.wellFormed ctx.hasArity = true) : f.syntaxOk = true := by
  induction f with
  | pequal a b =>
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨termSyntax ha, termSyntax hb⟩
  | pnot _ ih => exact ih h
  | por _ _ ia ib =>
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ia ha, ib hb⟩

theorem pequalOk {a b : Term} (ha : TermOk ctx a) (hb : TermOk ctx b) :
    (pequal a b).wellFormed ctx.hasArity = true :=
  Bool.and_eq_true_iff.mpr ⟨ha, hb⟩

theorem porOk {a b : Formula} (ha : a.wellFormed ctx.hasArity = true)
    (hb : b.wellFormed ctx.hasArity = true) : (por a b).wellFormed ctx.hasArity = true :=
  Bool.and_eq_true_iff.mpr ⟨ha, hb⟩

theorem axiomMember {f : Formula} (facts : Wrapper.Facts ctx)
    (mem : f ∈ Wrapper.requiredAxioms) (wf : f.wellFormed ctx.hasArity = true) :
    Derives ctx f :=
  .step (method := .axiom) (premises := []) (extras := .none)
    (by simp [Level1.step, wf, formulaSyntax wf, facts.axioms _ mem]) (by simp)

theorem theoremMember {f : Formula} (facts : Wrapper.Facts ctx)
    (mem : f ∈ Wrapper.requiredTheorems) (wf : f.wellFormed ctx.hasArity = true) :
    Derives ctx f :=
  .step (method := .theorem) (premises := []) (extras := .none)
    (by simp [Level1.step, wf, formulaSyntax wf, facts.theorems _ mem]) (by simp)

theorem instantiate {f : Formula} (pf : Derives ctx f) (sigma : Substitution)
    (ok : substitutionOk sigma = true)
    (wf : (f.substitute sigma).wellFormed ctx.hasArity = true) :
    Derives ctx (f.substitute sigma) :=
  .step (method := .instantiation) (premises := [f]) (extras := .substitution sigma)
    (by simp [Level1.step, ok, wf, formulaSyntax wf])
    (fun g mem => (List.mem_singleton.mp mem).symm ▸ pf)

local notation "x" => Term.var "X"
local notation "y" => Term.var "Y"
local notation "z" => Term.var "Z"
local notation "qnil" => Term.quote Object.nil
local notation "qt" => Term.quote Object.truth

theorem applyNegative {a b : Formula} (h : Derives ctx (pnot a)) (rule : Derives ctx (por a b)) :
    Derives ctx b :=
  contract (cut rule (commute (expand
    (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed rule)).2
    (Bool.and_eq_true_iff.mp (syntaxOk rule)).2 h)))

theorem expandWf {p f : Formula} (wf : p.wellFormed ctx.hasArity = true) (h : Derives ctx f) :
    Derives ctx (por p f) :=
  expand wf (formulaSyntax wf) h

theorem sideWf {p f : Formula} (h : Derives ctx (por p f)) : p.wellFormed ctx.hasArity = true :=
  (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).1

theorem rightWf {p f : Formula} (h : Derives ctx (por p f)) : f.wellFormed ctx.hasArity = true :=
  (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).2

theorem usePositive {p a b : Formula} (h : Derives ctx (por p a))
    (rule : Derives ctx (por (pnot a) b)) : Derives ctx (por p b) :=
  cut (commute h) rule

theorem useNegative {p a b : Formula} (h : Derives ctx (por p (pnot a)))
    (rule : Derives ctx (por a b)) : Derives ctx (por p b) :=
  commute (cut rule (commute h))

theorem transitivity {p : Formula} (facts : Wrapper.Facts ctx) {a b c : Term}
    (h : Derives ctx (por p (pequal a b))) (h' : Derives ctx (por p (pequal b c))) :
    Derives ctx (por p (pequal a c)) := by
  have ⟨wa, wb⟩ := Bool.and_eq_true_iff.mp (rightWf h)
  have wc := (Bool.and_eq_true_iff.mp (rightWf h')).2
  let f := por (pnot (pequal x y)) (por (pnot (pequal y z)) (pequal x z))
  have rule : Derives ctx (por (pnot (pequal a b)) (por (pnot (pequal b c)) (pequal a c))) :=
    instantiate (theoremMember facts (f := f) (by decide) rfl) [("X", a), ("Y", b), ("Z", c)]
      (by simp [substitutionOk, variableName, termSyntax wa, termSyntax wb, termSyntax wc])
      (porOk (pequalOk wa wb) (porOk (pequalOk wb wc) (pequalOk wa wc)))
  exact applyDisjoined h' (usePositive h rule)

theorem symmetry {p : Formula} (facts : Wrapper.Facts ctx) {a b : Term}
    (h : Derives ctx (por p (pequal a b))) : Derives ctx (por p (pequal b a)) := by
  have ⟨wa, wb⟩ := Bool.and_eq_true_iff.mp (rightWf h)
  let f := por (pnot (pequal x y)) (pequal y x)
  have rule : Derives ctx (por (pnot (pequal a b)) (pequal b a)) :=
    instantiate (theoremMember facts (f := f) (by decide) rfl) [("X", a), ("Y", b)]
      (by simp [substitutionOk, variableName, termSyntax wa, termSyntax wb])
      (porOk (pequalOk wa wb) (pequalOk wb wa))
  exact usePositive h rule

theorem notBoth (facts : Wrapper.Facts ctx) {a : Term} (wa : TermOk ctx a) :
    Derives ctx (por (pnot (pequal a qt)) (literal a)) := by
  let f := por (pnot (pequal x qt)) (literal x)
  exact instantiate (theoremMember facts (f := f) (by decide) rfl) [("X", a)]
    (by simp [substitutionOk, variableName, termSyntax wa])
    (porOk (pequalOk wa (b := qt) rfl) (pequalOk wa (b := qnil) rfl))

theorem transferNotNil {p : Formula} (facts : Wrapper.Facts ctx) {a b : Term}
    (h : Derives ctx (por p (literal b))) (eq : Derives ctx (por p (pequal a b))) :
    Derives ctx (por p (literal a)) := by
  have ⟨wa, wb⟩ := Bool.and_eq_true_iff.mp (rightWf eq)
  let f := Wrapper.substituteIntoNotPequalTheorem
  have rule : Derives ctx (por (pequal b qnil) (por (pnot (pequal a b)) (literal a))) :=
    instantiate (theoremMember facts (f := f) (by decide) rfl) [("X", b), ("Y", qnil), ("Z", a)]
      (by simp [substitutionOk, variableName, termSyntax wa, termSyntax wb,
        show (qnil).syntaxOk = true from rfl])
      (porOk (pequalOk wb (b := qnil) rfl) (porOk (pequalOk wa wb) (pequalOk wa (b := qnil) rfl)))
  exact applyDisjoined eq (useNegative h rule)

theorem ifOk (facts : Wrapper.Facts ctx) {b : Branches}
    (wa : TermOk ctx b.test) (wb : TermOk ctx b.yes) (wc : TermOk ctx b.no) :
    TermOk ctx (ifTerm b) := by
  simp [TermOk, ifTerm, Term.wellFormed, Arguments.wellFormed, Arguments.length,
    facts.ifArity, functionName, wa, wb, wc]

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

theorem ifWhenNil (facts : Wrapper.Facts ctx) {b : Branches}
    (wa : TermOk ctx b.test) (wb : TermOk ctx b.yes) (wc : TermOk ctx b.no) :
    Derives ctx (por (literal b.test) (pequal (ifTerm b) b.no)) :=
  branchAxiomDerives facts true wa wb wc

theorem ifWhenNotNil (facts : Wrapper.Facts ctx) {b : Branches}
    (wa : TermOk ctx b.test) (wb : TermOk ctx b.yes) (wc : TermOk ctx b.no) :
    Derives ctx (por (pequal b.test qnil) (pequal (ifTerm b) b.yes)) :=
  branchAxiomDerives facts false wa wb wc

theorem ifWhenSame (facts : Wrapper.Facts ctx) {b : Branches}
    (wa : TermOk ctx b.test) (wb : TermOk ctx b.yes) (wc : TermOk ctx b.no) :
    Derives ctx (por (pnot (pequal b.yes b.no)) (pequal (ifTerm b) b.yes)) := by
  let f := por (pnot (pequal y z)) (pequal (ifTerm ⟨x, y, z⟩) y)
  have baseWf : f.wellFormed ctx.hasArity = true :=
    porOk rfl (pequalOk (ifOk facts (b := ⟨x, y, z⟩) rfl rfl rfl) rfl)
  exact instantiate (theoremMember facts (f := f) (by decide) baseWf)
    [("X", b.test), ("Y", b.yes), ("Z", b.no)]
    (by simp [substitutionOk, variableName, termSyntax wa, termSyntax wb, termSyntax wc])
    (porOk (pequalOk wb wc) (pequalOk (ifOk facts wa wb wc) wb))

local notation "equalTerm" =>
  (fun a b => Term.call "EQUAL" (Arguments.cons a (Arguments.cons b Arguments.nil)))

theorem equalTermOk (facts : Wrapper.Facts ctx) {a b : Term}
    (wa : TermOk ctx a) (wb : TermOk ctx b) : TermOk ctx (equalTerm a b) := by
  simp [TermOk, Term.wellFormed, Arguments.wellFormed, Arguments.length, facts.equalArity,
    functionName, wa, wb]

theorem equalWhenSame (facts : Wrapper.Facts ctx) {a b : Term}
    (wa : TermOk ctx a) (wb : TermOk ctx b) :
    Derives ctx (por (pnot (pequal a b)) (pequal (equalTerm a b) qt)) := by
  let f := por (pnot (pequal x y)) (pequal (equalTerm x y) qt)
  have wf : f.wellFormed ctx.hasArity = true :=
    porOk rfl (pequalOk (equalTermOk facts (a := x) (b := y) rfl rfl) rfl)
  exact instantiate (axiomMember facts (f := f) (by decide) wf) [("X", a), ("Y", b)]
    (by simp [substitutionOk, variableName, termSyntax wa, termSyntax wb])
    (porOk (pequalOk wa wb) (pequalOk (equalTermOk facts wa wb) rfl))

theorem equalWhenDiff (facts : Wrapper.Facts ctx) {a b : Term}
    (wa : TermOk ctx a) (wb : TermOk ctx b) :
    Derives ctx (por (pequal a b) (pequal (equalTerm a b) qnil)) := by
  let f := por (pequal x y) (pequal (equalTerm x y) qnil)
  have wf : f.wellFormed ctx.hasArity = true :=
    porOk rfl (pequalOk (equalTermOk facts (a := x) (b := y) rfl rfl) rfl)
  exact instantiate (axiomMember facts (f := f) (by decide) wf) [("X", a), ("Y", b)]
    (by simp [substitutionOk, variableName, termSyntax wa, termSyntax wb])
    (porOk (pequalOk wa wb) (pequalOk (equalTermOk facts wa wb) rfl))

end Silmaril.Milawa.Level4.Proofs.ClauseRuleSupport
