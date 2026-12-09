module

public import Silmaril.Logic.Milawa.Level5.Fixed.Defs
public import Silmaril.Logic.Milawa.Level5.Context.Defs
import Silmaril.Proofs.Logic.Milawa.Level5.Context
import Silmaril.Proofs.Logic.Milawa.Level5.Equivalence
import Silmaril.Proofs.Logic.Milawa.Level5.Propositional
import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.Level5.Fixed.Proofs

open Level5.Proofs
open Formula (pequal pnot por)
open Level1 (Derives)

variable {ctx : Context}

private def template : IfRule → Relation → Formula
  | .nilBranch, .equal => Source.rwTheoremIffImpliesEqualIfSpecialcaseNil
  | .nilBranch, .iff => Source.rwTheoremIffImpliesIffIfSpecialcaseNil
  | .trueBranch, .equal => Source.rwTheoremIffImpliesEqualIfSpecialcaseT
  | .trueBranch, .iff => Source.rwTheoremIffImpliesIffIfSpecialcaseT
  | .combined, .equal => Source.rwTheoremIffImpliesEqualIfCombined
  | .combined, .iff => Source.rwTheoremIffImpliesIffIfCombined
  | .sameTarget, .equal => Source.rwTheoremEqualOfIfXYY
  | .sameTarget, .iff => Source.rwTheoremIffOfIfXYY

private def sigma (d : Conditional) : IfRule → Substitution
  | .nilBranch => [("X1", d.a₁), ("Y1", d.b₁), ("Z1", d.c₁), ("Z2", d.c₂)]
  | .trueBranch => [("X1", d.a₁), ("X2", d.a₂), ("Y1", d.b₁), ("Y2", d.b₂), ("Z1", d.c₁)]
  | .combined =>
    [("X1", d.a₁), ("X2", d.a₂), ("Y1", d.b₁), ("Y2", d.b₂), ("Z1", d.c₁), ("Z2", d.c₂)]
  | .sameTarget => [("X1", d.a₁), ("X2", d.a₂), ("Y", d.b₁), ("Z", d.c₁), ("W", d.b₂)]

private def implication (rule : IfRule) (rel : Relation) (d : Conditional) : Formula :=
  let result := d.result rule rel
  match d.premises rule rel with
  | [a, b] => por (pnot a) (por (pnot b) result)
  | [a, _, c] =>
    let b := match rule with
      | .trueBranch => pequal d.a₂ nil
      | _ => pnot (por (literal (negated d.a₂)) (equation rel.name d.b₁ d.b₂))
    por (pnot a) (por b (por (pnot c) result))
  | _ => result

private theorem implicationEq (rule : IfRule) (rel : Relation) (d : Conditional) :
    (template rule rel).substitute (sigma d rule) = implication rule rel d := by
  cases rule <;> cases rel <;> rfl

set_option linter.unusedSimpArgs false in
private theorem implicationDerives (ad : SourceContext ctx) (p : Option Formula) (rule : IfRule)
    (rel : Relation) (d : Conditional) (extra : d.suppliedTermOk ctx rule = true)
    (hyps : ∀ f ∈ d.premises rule rel, Derives ctx (withDisjunct p f)) :
    Derives ctx (implication rule rel d) := by
  have hypWf : ∀ f ∈ d.premises rule rel, f.wellFormed ctx.hasArity = true :=
    fun f hf => stripWellFormed (hyps f hf)
  have concrete : ∀ binding ∈ sigma d rule, TermOk ctx binding.2 := by
    cases rule <;> cases rel <;>
      simp only [sigma, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Conditional.premises, Conditional.suppliedTermOk, Formula.wellFormed, equation, Relation.name,
        literal, negated, call, Arguments.ofList, Term.wellFormed, Arguments.wellFormed, Arguments.length,
        truth, nil, functionName, ad.iffArity, ad.equalArity, ad.notArity, Bool.and_eq_true,
        Bool.and_true, Bool.true_and, TermOk] at hypWf extra ⊢ <;> grind
  have wf : (implication rule rel d).wellFormed ctx.hasArity = true := by
    cases rule <;> cases rel <;>
      simp only [sigma, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        implication, Conditional.premises, Conditional.result, Formula.wellFormed, equation, Relation.name,
        literal, negated, conditional, call, Arguments.ofList, Term.wellFormed, Arguments.wellFormed,
        Arguments.length, truth, nil, functionName, ad.iffArity, ad.equalArity, ad.notArity, ad.ifArity,
        Bool.and_eq_true, Bool.and_true, Bool.true_and, TermOk] at concrete ⊢ <;>
        (repeat first | assumption | rfl | constructor | grind)
  have ok : substitutionOk (sigma d rule) = true := by
    have names : ∀ binding ∈ sigma d rule, variableName binding.1 = true := by
      cases rule <;> simp [sigma, variableName]
    exact List.all_eq_true.mpr fun binding hb =>
      Bool.and_eq_true_iff.mpr ⟨names binding hb, termSyntax (concrete binding hb)⟩
  have base := sourceTheorem ad (f := template rule rel) (by cases rule <;> cases rel <;> decide)
  simpa only [implicationEq] using instanceOf base (sigma d rule) (by rwa [implicationEq]) ok

theorem conditionalDerives (ad : SourceContext ctx) {rule : IfRule} {rel : Relation} {disjoined : Bool}
    {claim : Formula} {premises : List Formula}
    (ok : conditionalOk ctx rule rel disjoined claim premises = true)
    (hyps : ∀ f ∈ premises, Derives ctx f) : Derives ctx claim := by
  unfold conditionalOk at ok
  split at ok
  · cases ok
  rename_i p d _
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨rfl, rfl⟩, extra⟩ := ok
  have h : ∀ f ∈ d.premises rule rel, Derives ctx (withDisjunct p f) :=
    fun f hf => hyps _ (List.mem_map_of_mem hf)
  have base := implicationDerives ad p rule rel d extra h
  cases rule <;> simp only [Conditional.premises, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, implication] at h base
  · rcases h with ⟨a, b⟩
    exact usePremise p b (usePremise p a (addDisjunct a base))
  · rcases h with ⟨a, b, c⟩
    exact usePremise p c (useNegativePremise p b (usePremise p a (addDisjunct a base)))
  · rcases h with ⟨a, b, c⟩
    exact usePremise p c (usePremise p b (usePremise p a (addDisjunct a base)))
  · rcases h with ⟨a, b, c⟩
    exact usePremise p c (usePremise p b (usePremise p a (addDisjunct a base)))

private def splitSide (d : Split) : Formula :=
  match d.q with
  | none => d.p
  | some q => por d.p q

private theorem splitBranch (d : Split) {u v : Formula} (h : Derives ctx (d.branch u v)) :
    Derives ctx (por (splitSide d) (por u v)) := by
  unfold Split.branch at h
  unfold splitSide
  split at h <;> rename_i heq <;> simp only [heq]
  · exact commute h
  · exact commute (assoc (assocRevInside (assocRev h)))

private theorem splitFormula (ad : SourceContext ctx) (d : Split)
    (x : Derives ctx (d.branch (literal (negated d.a)) (literal (negated d.b))))
    (y : Derives ctx (d.branch (literal d.a) (literal (negated d.c))))
    (z : Derives ctx (pequal d.target (negated (conditional d.a d.b d.c)))) :
    Derives ctx d.result := by
  have x := splitBranch d x
  have y := splitBranch d y
  have ⟨wa, wb, wc⟩ : TermOk ctx d.a ∧ TermOk ctx d.b ∧ TermOk ctx d.c := by
    have h := Level1.derives_wellFormed z
    simp only [Formula.wellFormed, negated, conditional, call, Arguments.ofList, Term.wellFormed,
      Arguments.wellFormed, Bool.and_eq_true, Bool.and_true] at h
    grind
  let left := por (literal (negated d.a)) (literal (negated d.b))
  let right := por (literal d.a) (literal (negated d.c))
  let body := negated (conditional d.a d.b d.c)
  have theoremInstance : Derives ctx (por (pnot left) (por (pnot right) (literal body))) :=
    instanceOf (sourceTheorem ad (f := Source.clauseTheoremAuxSplitNegative) (by decide))
      [("X", d.a), ("Y", d.b), ("Z", d.c)]
      (orOk (stripWellFormed (p := some (splitSide d)) (f := left) x)
        (orOk (stripWellFormed (p := some (splitSide d)) (f := right) y)
          (literalOk (negatedOk ad (conditionalTermOk ad wa wb wc)))))
      (by simp [substitutionOk, variableName, termSyntax wa, termSyntax wb, termSyntax wc])
  have pf := disjoinedCut y (disjoinedMP x theoremInstance)
  have result : Derives ctx (por (splitSide d) (literal d.target)) :=
    replaceLiteral ad (some (splitSide d)) (addDisjunct (p := some (splitSide d)) pf z) pf
  have h := commute result
  unfold Split.result
  unfold splitSide at h
  split <;> rename_i heq <;> simp only [heq] at h
  · exact h
  · exact assoc h

theorem splitDerives (ad : SourceContext ctx) {withSuffix : Bool} {claim : Formula}
    {premises : List Formula} (ok : splitOk withSuffix claim premises = true)
    (hyps : ∀ f ∈ premises, Derives ctx f) : Derives ctx claim := by
  unfold splitOk at ok
  split at ok
  · cases ok
  rename_i d _
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true ok
  exact splitFormula ad d (hyps _ (by simp [Split.premises]))
    (hyps _ (by simp [Split.premises])) (hyps _ (by simp [Split.premises]))


end Silmaril.Milawa.Level5.Fixed.Proofs
