module

public import Silmaril.Logic.Milawa.Level6.Context.Defs
public import Silmaril.Logic.Milawa.ClauseRules.Frontier.Defs
import Silmaril.Logic.Milawa.Level6.Context.Thms
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Builders.Prop
import Silmaril.Proofs.Logic.Milawa.Builders.Equality

public section

namespace Silmaril.Milawa.Level6.Proofs

open Builders Builders.Proofs ClauseRules Level1
open Source (neg n t)

local infix:64 " ≐ " => Formula.pequal
local infixr:55 " ⋎ " => Formula.por
local prefix:65 "∼" => Formula.pnot

variable {ctx : Context}

def standardArity (name : String) (arity : Nat) : Bool :=
  (name == "NOT" && arity == 1) || (name == "EQUAL" && arity == 2) ||
    (name == "IFF" && arity == 2) || (name == "IF" && arity == 3)

private theorem standardLe (normal : NormalArities ctx) (name : String) (arity : Nat)
    (h : standardArity name arity = true) : ctx.hasArity name arity = true := by
  simp only [standardArity, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩)
  · exact normal.notArity
  · exact normal.equalArity
  · exact normal.iffArity
  · exact normal.ifArity

private theorem gateWf (normal : NormalArities ctx) {f : Formula}
    (member : f ∈ Source.axiomGates ++ Source.theoremGates) : FormulaOK ctx f := by
  have checked : ((Source.axiomGates ++ Source.theoremGates).all
    (Formula.wellFormed standardArity)) = true := by decide +kernel
  exact wfFormulaMono f (List.all_eq_true.1 checked _ member) (standardLe normal)

@[expose] def xyz (a b c : Term) : Substitution := [("X", a), ("Y", b), ("Z", c)]

private theorem lookupXYZ {a b c val : Term} {name : String} (hw : (xyz a b c).lookup name = some val)
    (ha : TermOK ctx a) (hb : TermOK ctx b) (hc : TermOK ctx c) : TermOK ctx val := by
  simp only [xyz, List.lookup_cons, List.lookup_nil] at hw
  split at hw
  · cases hw
    exact ha
  · split at hw
    · cases hw
      exact hb
    · split at hw
      · cases hw
        exact hc
      · contradiction

private theorem instXYZ {f : Formula} {a b c : Term} (wf : FormulaOK ctx f) (d : Derives ctx f)
    (ha : TermOK ctx a) (hb : TermOK ctx b) (hc : TermOK ctx c) :
    Derives ctx (f.substitute (xyz a b c)) :=
  instantiate _ d (by simp [xyz, substitutionOk, variableName, syntaxTerm ha, syntaxTerm hb,
    syntaxTerm hc]) (wfSubstFormula _ wf (fun _ _ h => lookupXYZ h ha hb hc))

theorem axiomXYZ (ready : SourceContext ctx) {f : Formula} (member : f ∈ Source.axiomGates)
    {a b c : Term} (ha : TermOK ctx a) (hb : TermOK ctx b) (hc : TermOK ctx c) :
    Derives ctx (f.substitute (xyz a b c)) :=
  let wf := gateWf ready.arities (List.mem_append_left _ member)
  instXYZ wf (axiomEntry wf (ready.hasAxiom f member)) ha hb hc

theorem theoremXYZ (ready : SourceContext ctx) {f : Formula} (member : f ∈ Source.theoremGates)
    {a b c : Term} (ha : TermOK ctx a) (hb : TermOK ctx b) (hc : TermOK ctx c) :
    Derives ctx (f.substitute (xyz a b c)) :=
  let wf := gateWf ready.arities (List.mem_append_right _ member)
  instXYZ wf (theoremEntry wf (ready.hasTheorem f member)) ha hb hc

theorem wfNot (normal : NormalArities ctx) {a : Term} (h : TermOK ctx a) :
    TermOK ctx (notTerm a) :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, normal.notArity⟩,
    Bool.and_eq_true_iff.mpr ⟨h, rfl⟩⟩

theorem wfNegativeGut {a gut : Term} (h : negativeGuts a = some gut) (wf : TermOK ctx a) :
    TermOK ctx gut := by
  unfold negativeGuts at h
  split at h <;> first | contradiction | (simp only [Option.some.injEq] at h; subst gut)
  all_goals simp only [TermOK, Term.wellFormed, Arguments.wellFormed, Bool.and_eq_true] at wf
  all_goals first | exact wf.2.1 | exact wf.2.2.1

theorem wfIfParts {a b c : Term} (wf : TermOK ctx (ifTerm a b c)) :
    TermOK ctx a ∧ TermOK ctx b ∧ TermOK ctx c := by
  simp only [TermOK, ifTerm, Term.wellFormed, Arguments.wellFormed, Bool.and_eq_true] at wf
  exact ⟨wf.2.1, wf.2.2.1, wf.2.2.2.1⟩

theorem ifPartsEq {term a b c : Term} (h : ifParts term = some (a, b, c)) :
    term = ifTerm a b c := by
  unfold ifParts at h
  split at h
  · cases h
    rfl
  · contradiction

theorem negativeStandardize (ready : SourceContext ctx) {a gut : Term}
    (h : negativeGuts a = some gut) (wf : TermOK ctx a) :
    Derives ctx (a ≐ notTerm gut) := by
  have w := wfNegativeGut h wf
  unfold negativeGuts at h
  split at h <;> first | contradiction | (simp only [Option.some.injEq] at h; subst gut)
  · exact reflexivity ready.factorBasis.toEqualityBasis wf
  · have law : Derives ctx (notTerm _ ≐ _) :=
      axiomXYZ ready (f := Source.definitionOfNot) (by decide) w
        (b := n) rfl (c := n) rfl
    have symm : Derives ctx (∼(_ ≐ _) ⋎ (_ ≐ _)) :=
      theoremXYZ ready (f := Builders.Source.symmetry) (by decide)
        (wfNot ready.arities w) wf (c := n) rfl
    exact mp law symm
  · exact theoremXYZ ready (f := Source.standardizeNil "EQUAL" true) (by decide) w
      (b := n) rfl (c := n) rfl
  · exact theoremXYZ ready (f := Source.standardizeNil "EQUAL" false) (by decide) w
      (b := n) rfl (c := n) rfl
  · exact theoremXYZ ready (f := Source.standardizeNil "IFF" true) (by decide) w
      (b := n) rfl (c := n) rfl
  · exact theoremXYZ ready (f := Source.standardizeNil "IFF" false) (by decide) w
      (b := n) rfl (c := n) rfl

theorem replaceLiteralLaw (ready : SourceContext ctx) {orig repl : Term}
    (same : Derives ctx (repl ≐ orig)) : Derives ctx ((orig ≐ n) ⋎ literal repl) := by
  have w := wfEq (derives_wellFormed same)
  have law : Derives ctx ((orig ≐ n) ⋎ ∼(repl ≐ orig) ⋎ literal repl) :=
    theoremXYZ ready (f := Source.neqSubstitution) (by decide) w.2 (b := n) rfl w.1
  exact commute (mp same (rotate law))

theorem notPair (ready : SourceContext ctx) {a : Term} (wf : TermOK ctx a) :
    Derives ctx ((a ≐ n) ⋎ (notTerm a ≐ n)) ∧
    Derives ctx (literal a ⋎ literal (notTerm a)) := by
  have whenNil : Derives ctx (literal a ⋎ (notTerm a ≐ t)) :=
    theoremXYZ ready (f := Source.notWhenNil) (by decide) wf (b := n) rfl (c := n) rfl
  have notBoth : Derives ctx (∼(notTerm a ≐ t) ⋎ literal (notTerm a)) :=
    theoremXYZ ready (f := Source.notTOrNotNil) (by decide) (wfNot ready.arities wf)
      (b := n) rfl (c := n) rfl
  exact ⟨theoremXYZ ready (f := Source.notWhenNotNil) (by decide) wf (b := n) rfl (c := n) rfl,
    cut (commute whenNil) notBoth⟩

theorem negativePair (ready : SourceContext ctx) {a gut : Term}
    (h : negativeGuts a = some gut) (wf : TermOK ctx a) :
    Derives ctx ((gut ≐ n) ⋎ (a ≐ n)) ∧ Derives ctx (literal gut ⋎ literal a) := by
  have original := negativeStandardize ready h wf
  obtain ⟨nils, lits⟩ := notPair ready (wfNegativeGut h wf)
  exact ⟨contextualTransitivity ready.factorBasis.toEqualityBasis
      (expand (mkWfEq (wfNegativeGut h wf) rfl) original) nils,
    commute (cut (replaceLiteralLaw ready original) (commute lits))⟩

theorem complementPair (ready : SourceContext ctx) {a : Term} (wf : TermOK ctx a) :
    Derives ctx (literal a ⋎ literal (complement a)) := by
  unfold complement
  split
  next gut =>
    have gutWf : TermOK ctx gut := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp wf).2).1
    exact commute (notPair ready gutWf).2
  next => exact (notPair ready wf).2

private theorem quotedDifferent (ready : SourceContext ctx) {value : Object} (h : value ≠ .nil) :
    Derives ctx (literal (.quote value)) := by
  let q := Term.quote value
  let k := Source.equal q n
  have wf : TermOK ctx k :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, ready.arities.equalArity⟩, rfl⟩
  have evaluates : Derives ctx (k ≐ n) := by
    apply Derives.step (method := .baseEval) (extras := .none) (premises := [])
    · have ok : baseEval "EQUAL" [value, .nil] = some .nil := by
        simp [baseEval, Object.bool, h]
      change (Formula.pequal k n).syntaxOk &&
        (k.wellFormed ctx.hasArity (fun _ => true) &&
          decide (baseEval "EQUAL" [value, .nil] = some .nil)) = true
      simp [syntaxFormula (mkWfEq (b := n) wf rfl), wf, ok]
    · simp
  have sameWouldBeTrue : Derives ctx (literal q ⋎ (k ≐ t)) :=
    axiomXYZ ready (f := Source.equalWhenSame) (by decide)
      (a := q) rfl (b := n) rfl (c := n) rfl
  have notBoth : Derives ctx (∼(k ≐ t) ⋎ literal k) :=
    theoremXYZ ready (f := Source.notTOrNotNil) (by decide) wf
      (b := n) rfl (c := n) rfl
  exact mp evaluates (commute (cut (commute sameWouldBeTrue) notBoth))

theorem obviousDerives (ready : SourceContext ctx) {a : Term}
    (h : obvious a = true) (wf : TermOK ctx a) : Derives ctx (literal a) := by
  unfold obvious at h
  split at h
  next gut neg =>
    simp only [decide_eq_true_eq] at h
    subst gut
    exact mp (reflexivity ready.factorBasis.toEqualityBasis (a := n) rfl) (negativePair ready neg wf).2
  next =>
    split at h
    next value => exact quotedDifferent ready (of_decide_eq_true h)
    next => contradiction

end Silmaril.Milawa.Level6.Proofs
