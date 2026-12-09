module

public import Silmaril.Logic.Milawa.Level4.Wrapper.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional

public section

namespace Silmaril.Milawa.Level4.Proofs.BuilderSupport

open Formula (pequal por pnot)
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

theorem applyNegative {a b : Formula} (h : Derives ctx (pnot a)) (rule : Derives ctx (por a b)) :
    Derives ctx b :=
  contract (cut rule (commute (expand
    (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed rule)).2
    (Bool.and_eq_true_iff.mp (syntaxOk rule)).2 h)))

theorem binaryOk {name : String} {a b : Term} (nameOk : functionName name = true)
    (arity : ctx.hasArity name 2 = true) (wa : TermOk ctx a) (wb : TermOk ctx b) :
    TermOk ctx (.call name (.cons a (.cons b .nil))) := by
  simp [TermOk, Term.wellFormed, Arguments.wellFormed, Arguments.length, nameOk, arity, wa, wb]

local notation "x" => Term.var "X"
local notation "y" => Term.var "Y"
local notation "z" => Term.var "Z"
local notation "qnil" => Term.quote Object.nil
local notation "qt" => Term.quote Object.truth
local notation "equalTerm" => (fun a b => Term.call "EQUAL" (Arguments.cons a (Arguments.cons b Arguments.nil)))

theorem transitivity (facts : Wrapper.Facts ctx) {a b c : Term}
    (h : Derives ctx (pequal a b)) (h' : Derives ctx (pequal b c)) : Derives ctx (pequal a c) := by
  have ⟨wa, wb⟩ := Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)
  have wc := (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h')).2
  let f := por (pnot (pequal x y)) (por (pnot (pequal y z)) (pequal x z))
  have rule : Derives ctx (por (pnot (pequal a b)) (por (pnot (pequal b c)) (pequal a c))) :=
    instantiate (theoremMember facts (f := f) (by decide) rfl) [("X", a), ("Y", b), ("Z", c)]
      (by simp [substitutionOk, variableName, termSyntax wa, termSyntax wb, termSyntax wc])
      (porOk (pequalOk wa wb) (porOk (pequalOk wb wc) (pequalOk wa wc)))
  exact applyImplication h' (applyImplication h rule)

theorem notBoth (facts : Wrapper.Facts ctx) {a : Term} (wa : TermOk ctx a) :
    Derives ctx (por (pnot (pequal a qt)) (pnot (pequal a qnil))) := by
  let f := por (pnot (pequal x qt)) (pnot (pequal x qnil))
  exact instantiate (theoremMember facts (f := f) (by decide) rfl) [("X", a)]
    (by simp [substitutionOk, variableName, termSyntax wa])
    (porOk (pequalOk wa (b := qt) rfl) (pequalOk wa (b := qnil) rfl))

theorem quoteNe (facts : Wrapper.Facts ctx) {a b : Object} (hne : a ≠ b) :
    Derives ctx (pnot (pequal (.quote a) (.quote b))) := by
  let left := equalTerm (.quote a) (.quote b)
  have wf : TermOk ctx left := binaryOk rfl facts.equalArity rfl rfl
  have eval : Derives ctx (pequal left qnil) :=
    .step (method := .baseEval) (premises := []) (extras := .none)
      (by
        have ws := formulaSyntax (pequalOk wf (b := qnil) rfl)
        simp only [Level1.step, ws, Bool.true_and]
        change left.wellFormed ctx.hasArity (fun _ => true) &&
          decide (Level1.baseEval "EQUAL" [a, b] = some Object.nil) = true
        simp [wf, Level1.baseEval, Object.bool, hne])
      (by simp)
  have unequal := applyImplication eval (commute (notBoth facts wf))
  let f := por (pnot (pequal x y)) (pequal (equalTerm x y) qt)
  have sourceWf : f.wellFormed ctx.hasArity = true :=
    porOk rfl (pequalOk (binaryOk (name := "EQUAL") (a := x) (b := y)
      rfl facts.equalArity rfl rfl) rfl)
  have rule : Derives ctx (por (pnot (pequal (.quote a) (.quote b))) (pequal left qt)) :=
    instantiate (axiomMember facts (f := f) (by decide) sourceWf) [("X", .quote a), ("Y", .quote b)]
      (by rfl)
      (porOk rfl (pequalOk wf rfl))
  exact applyNegative unequal (commute rule)

end Silmaril.Milawa.Level4.Proofs.BuilderSupport
