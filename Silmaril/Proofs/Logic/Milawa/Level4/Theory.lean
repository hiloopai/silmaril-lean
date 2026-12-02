module

public import Silmaril.Logic.Milawa.Level4.Wrapper.Defs

public section

namespace Silmaril.Milawa.Level4.Proofs.Theory

open Formula (pequal por pnot)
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

end Silmaril.Milawa.Level4.Proofs.Theory
