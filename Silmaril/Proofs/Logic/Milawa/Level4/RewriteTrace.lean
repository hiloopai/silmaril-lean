module

public import Silmaril.Logic.Milawa.Level4.RewriteTrace.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level4.Wrapper.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.BuilderSupport
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional

public section

namespace Silmaril.Milawa.Level4.RewriteTrace.Proofs

open Formula (por pnot pequal)
open AuxSplit (notTerm literal)
open Level1 (Derives)
open Level4.Proofs.BuilderSupport
open Level4.Proofs.Propositional

private theorem checkRule_iff (ctx : Context) (r : Rule) :
    r.check ctx = true ↔ r.TypedGuard ctx := by
  simp only [Rule.check, Context.hasArity, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, and_assoc]
  exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩,
    fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

private theorem prefix_iff (ctx : Context) (side : Option Formula) :
    prefixOk ctx side = true ↔ ∀ p, side = some p → p.wellFormed ctx.hasArity = true := by
  cases side <;> simp [prefixOk]

private theorem sigma_iff (ctx : Context) (sigma : Substitution) :
    sigmaOk ctx sigma = true ↔ ∀ binding ∈ sigma,
      variableName binding.1 = true ∧ termOk ctx binding.2 = true := by
  simp [sigmaOk, List.all_eq_true, Prod.forall]

theorem sourceOk_iff (ctx : Context) (mode : Mode) (claim : Formula) (premises : List Formula)
    (extras : Option Extras) :
    sourceOk ctx mode claim premises extras = true ↔ SourceGuard ctx mode claim premises extras := by
  cases extras with
  | none => simp [sourceOk, SourceGuard]
  | some e => simp [sourceOk, SourceGuard, checkRule_iff, prefix_iff, sigma_iff, and_assoc]

private theorem argsLength (args : Arguments) (sigma : Substitution) :
    (args.substitute sigma).length = args.length := by
  induction args using Arguments.rec (motive_1 := fun _ => True) with
  | var | quote | call | lambda => trivial
  | nil => rfl
  | cons _ _ _ ih => simp [Arguments.substitute, Arguments.length, ih]

variable {ctx : Context}

private theorem lookup_wf {sigma : Substitution} {name : String} {value : Term}
    (sigmaWf : ∀ binding ∈ sigma, termOk ctx binding.2 = true)
    (found : sigma.lookup name = some value) : termOk ctx value = true := by
  obtain ⟨before, after, rfl, _⟩ := List.lookup_eq_some_iff.mp found
  exact sigmaWf (name, value) (by simp)

mutual
  private theorem substTerm {sigma : Substitution}
      (sigmaWf : ∀ binding ∈ sigma, termOk ctx binding.2 = true)
      (term : Term) (wf : termOk ctx term = true) : termOk ctx (term.substitute sigma) = true := by
    cases term with
    | var name =>
      cases found : sigma.lookup name with
      | none => simpa [Term.substitute, found] using wf
      | some value => simpa [Term.substitute, found] using lookup_wf sigmaWf found
    | quote value => rfl
    | call name args =>
      simp only [Term.substitute, Term.wellFormed, Bool.and_eq_true, argsLength] at wf ⊢
      exact ⟨wf.1, substArgs sigmaWf args wf.2⟩
    | lambda formals body actuals =>
      simp only [Term.substitute, Term.wellFormed, Bool.and_eq_true, argsLength] at wf ⊢
      exact ⟨wf.1, substArgs sigmaWf actuals wf.2⟩

  private theorem substArgs {sigma : Substitution}
      (sigmaWf : ∀ binding ∈ sigma, termOk ctx binding.2 = true)
      (args : Arguments) (wf : args.wellFormed ctx.hasArity (fun _ => true) = true) :
      (args.substitute sigma).wellFormed ctx.hasArity (fun _ => true) = true := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Arguments.substitute, Arguments.wellFormed, Bool.and_eq_true] at wf ⊢
      exact ⟨substTerm sigmaWf head wf.1, substArgs sigmaWf tail wf.2⟩
end

private theorem not_wf (ready : SourceContext ctx) {t : Term} (wf : termOk ctx t = true) :
    termOk ctx (notTerm t) = true := by
  change (functionName "NOT" && ctx.hasArity "NOT" 1 && (termOk ctx t && true)) = true
  simp [ready.notArity, wf, functionName]

private theorem literal_wf {t : Term} (wf : termOk ctx t = true) :
    (literal t).wellFormed ctx.hasArity = true :=
  pequalOk wf (b := .quote .nil) rfl

private theorem chain_wf (ready : SourceContext ctx) (hyps : List Term) {f : Formula}
    (hypWf : ∀ t ∈ hyps, termOk ctx t = true) (wf : f.wellFormed ctx.hasArity = true) :
    (hypothesesChain hyps f).wellFormed ctx.hasArity = true := by
  induction hyps with
  | nil => exact wf
  | cons t ts ih =>
    exact porOk (literal_wf (not_wf ready (hypWf t (by simp))))
      (ih (fun t ht => hypWf t (List.mem_cons_of_mem _ ht)))

private theorem substitute_chain (sigma : Substitution) (hyps : List Term) (f : Formula) :
    (hypothesesChain hyps f).substitute sigma =
      hypothesesChain (hyps.map (Term.substitute sigma)) (f.substitute sigma) := by
  induction hyps with
  | nil => rfl
  | cons t ts ih =>
    change por (literal (notTerm (t.substitute sigma))) ((hypothesesChain ts f).substitute sigma) = _
    rw [ih]
    rfl

private theorem instanceRule (ready : SourceContext ctx) (e : Extras)
    (rule : e.rule.TypedGuard ctx) (member : e.rule.formula ∈ ctx.theorems)
    (sigma : ∀ b ∈ e.sigma, variableName b.1 = true ∧ termOk ctx b.2 = true) :
    Derives ctx (hypothesesChain e.hypotheses e.goal) := by
  let base := goal e.rule.equiv e.rule.lhs e.rule.rhs
  have hysWf : ∀ t ∈ e.rule.hypotheses.map Hypothesis.term, termOk ctx t = true := by
    intro t ht
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ht
    exact rule.hypotheses h hh
  have arity : ctx.hasArity e.rule.equiv 2 = true := beq_iff_eq.mpr rule.equivArity
  have baseWf : base.wellFormed ctx.hasArity = true :=
    literal_wf (binaryOk rule.equivName arity rule.lhs rule.rhs)
  have wf : e.rule.formula.wellFormed ctx.hasArity = true := chain_wf ready _ hysWf baseWf
  have known : Derives ctx e.rule.formula :=
    .step (method := .theorem) (premises := []) (extras := .none)
      (by simp [Level1.step, wf, formulaSyntax wf, member]) (by simp)
  have sOK : substitutionOk e.sigma = true := by
    apply List.all_eq_true.mpr
    rintro ⟨name, term⟩ mem
    exact Bool.and_eq_true_iff.mpr ⟨(sigma _ mem).1, termSyntax (sigma _ mem).2⟩
  have hSub := fun binding mem => (sigma binding mem).2
  have resultWf : e.goal.wellFormed ctx.hasArity = true := literal_wf
    (binaryOk rule.equivName arity (substTerm hSub _ rule.lhs) (substTerm hSub _ rule.rhs))
  have hypSubWf : ∀ t ∈ e.hypotheses, termOk ctx t = true := by
    intro t ht
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ht
    exact substTerm hSub _ (rule.hypotheses h hh)
  have subEq : e.rule.formula.substitute e.sigma = hypothesesChain e.hypotheses e.goal := by
    unfold Rule.formula
    rw [substitute_chain, List.map_map]
    rfl
  have subWf : (e.rule.formula.substitute e.sigma).wellFormed ctx.hasArity = true :=
    subEq.symm ▸ chain_wf ready _ hypSubWf resultWf
  exact subEq ▸ instantiate known e.sigma sOK subWf

private def negativeTest (t : Term) : Formula := pequal (notTerm t) (.quote .nil)

private theorem hypothesisRule (ready : SourceContext ctx) (t : Term)
    (wf : termOk ctx t = true) : Derives ctx (por (pnot (test t)) (negativeTest t)) := by
  have closedWf (arg : Term) (argOk : termOk ctx arg = true) :
      (por (pnot (test arg)) (negativeTest arg)).wellFormed ctx.hasArity = true :=
    porOk (pequalOk (binaryOk (name := "IFF") (b := .quote .truth) rfl ready.iffArity argOk rfl)
      (b := .quote .truth) rfl) (pequalOk (not_wf ready argOk) (b := .quote .nil) rfl)
  have sourceWf : Wrapper.rewriteTraceTheorem.wellFormed ctx.hasArity = true := closedWf (.var "X") rfl
  have source := theoremMember ready (f := Wrapper.rewriteTraceTheorem) (by decide) sourceWf
  have sigmaOk : substitutionOk [("X", t)] = true := by
    simp [substitutionOk, variableName, termSyntax wf]
  exact instantiate source [("X", t)] sigmaOk (closedWf t wf)

private theorem tested_term_wf {side : Option Formula} {t : Term}
    (child : Derives ctx (under side (test t))) : termOk ctx t = true := by
  have h := Level1.derives_wellFormed child
  have wf : (test t).wellFormed ctx.hasArity = true := by
    cases side with
    | none => exact h
    | some p => exact (Bool.and_eq_true_iff.mp h).2
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp wf).1).2).1

private theorem discharge (ready : SourceContext ctx) (side : Option Formula) (hyps : List Term)
    {f : Formula} (pw : ∀ p, side = some p → p.wellFormed ctx.hasArity = true)
    (known : Derives ctx (under side (hypothesesChain hyps f)))
    (children : ∀ t ∈ hyps, Derives ctx (under side (test t))) : Derives ctx (under side f) := by
  induction hyps with
  | nil => exact known
  | cons t ts ih =>
    have child := children t (by simp)
    have rule := hypothesisRule ready t (tested_term_wf child)
    have next : Derives ctx (under side (hypothesesChain ts f)) := by
      cases side with
      | none => exact applyImplication (applyImplication child rule) known
      | some p =>
        have expanded := expand (pw p rfl) (formulaSyntax (pw p rfl)) rule
        exact applyDisjoined (applyDisjoined child expanded) known
    exact ih next (fun x hx => children x (List.mem_cons_of_mem _ hx))

theorem derives {mode : Mode} {claim : Formula} {premises : List Formula} {extras : Option Extras}
    (ready : SourceContext ctx) (accepted : sourceOk ctx mode claim premises extras = true)
    (children : ∀ f ∈ premises, Derives ctx f) : Derives ctx claim := by
  obtain ⟨e, _, _, pw, rule, member, sigma, rfl, rfl⟩ := (sourceOk_iff _ _ _ _ _).mp accepted
  have known := instanceRule ready e rule member sigma
  apply discharge ready e.side e.hypotheses pw
  · cases found : e.side with
    | none => simpa [under, found] using known
    | some p => simpa [under, found] using expand (pw p found) (formulaSyntax (pw p found)) known
  · exact fun t ht => children _ (List.mem_map_of_mem ht)

end Silmaril.Milawa.Level4.RewriteTrace.Proofs
