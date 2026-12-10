module

public import Silmaril.Logic.Institution.Metatheory.HOL.Syntax
public import Silmaril.Logic.HOLLight.Shallow.Thms

@[expose] public section

/-!
# Reducts and expansions of HOL models along signature extensions

`Model.reduct` forgets added constants and `Model.expand` gives it a right
inverse. Open-term denotations commute with reduct, yielding the satisfaction
condition for propositions and sequents.
-/

namespace Silmaril.Logic.Institution.Metatheory

open CategoryTheory Silmaril.Logic.HOLLight

universe u

namespace HOL

/-- The reduct of a model along a signature extension: the same type model, and the constants
of the smaller signature interpreted as in the larger one. -/
def Model.reduct {S T : HolSig} (h : S ≤ T) (M : Model.{u} T.sig) : Model.{u} S.sig where
  toTypeModel := M.toTypeModel
  constant n s hs := M.constant n s (lookup_of_prefix h.2 hs)

/-- Expand along a prefix extension, keeping the total interpretation of type operators.
For each new constant instance choose an inhabitant of its scheme's carrier.
This construction imposes no equations on the new symbols. -/
noncomputable def Model.expand {S T : HolSig} (_h : S ≤ T) (M : Model.{u} S.sig) :
    Model.{u} T.sig where
  toTypeModel := M.toTypeModel
  constant n s _ args :=
    if hs : S.sig.consts[n]? = some s then M.constant n s hs args
    else Classical.choice (s.body.denote M.toTypeModel (Carrier.assignment args)).property

@[simp] theorem Model.reduct_expand {S T : HolSig} (h : S ≤ T) (M : Model.{u} S.sig) :
    Model.reduct h (Model.expand h M) = M := by
  apply congrArg (HOLLight.Model.mk M.toTypeModel)
  funext n s hs args
  exact dite_eq_left hs

/-- Constant evaluation in a reduct is constant evaluation in the original model. -/
private theorem constEval_of_reduct {S T : HolSig} (h : S ≤ T) (M : Model.{u} T.sig)
    {ρ : TypeValuation.{u}} {c : Const} {A : Ty} {v : Value (Model.reduct h M) ρ A}
    (hc : ConstEval (Model.reduct h M) ρ c A v) : ConstEval M ρ c A v := by
  cases hc with
  | eq wf => exact .eq (Ty.wellFormed_of_prefix h.1 wf)
  | select wf => exact .select (Ty.wellFormed_of_prefix h.1 wf)
  | user lookup scheme arity wf =>
    exact .user (lookup_of_prefix h.2 lookup)
      ⟨Ty.wellFormed_of_prefix h.1 scheme.1, scheme.2⟩ arity
      (fun B hB => Ty.wellFormed_of_prefix h.1 (wf B hB))

/-- Evaluation in a reduct is evaluation in the original model, with the same value. -/
private theorem eval_of_reduct {S T : HolSig} (h : S ≤ T) (M : Model.{u} T.sig)
    {ρ : TypeValuation.{u}} {ν : FreeEnv (Model.reduct h M) ρ} {Γ : List Ty}
    {η : BoundEnv (Model.reduct h M) ρ Γ} {t : Tm} {A : Ty} {v : Value (Model.reduct h M) ρ A}
    (he : Eval (Model.reduct h M) ρ ν η t A v) : Eval M ρ ν η t A v := by
  induction he with
  | bvar η lookup wf => exact Eval.bvar (M := M) η lookup (Ty.wellFormed_of_prefix h.1 wf)
  | fvar η n wf => exact Eval.fvar (M := M) η n (Ty.wellFormed_of_prefix h.1 wf)
  | const η hc => exact Eval.const (M := M) η (constEval_of_reduct h M hc)
  | app _ _ ihf ihx => exact .app ihf ihx
  | lam wf _ ih => exact .lam (Ty.wellFormed_of_prefix h.1 wf) ih

/-- A term typed over the source has the same value in both models, also under binders. -/
theorem eval_reduct_iff {S T : HolSig} (h : S ≤ T) (M : Model.{u} T.sig)
    {ρ : TypeValuation.{u}} {ν : FreeEnv M ρ} {Γ : List Ty} {η : BoundEnv M ρ Γ}
    {t : Tm} {A : Ty} {v : Value M ρ A} (ht : HasType S.sig Γ t A) :
    Eval (Model.reduct h M) ρ ν η t A v ↔ Eval M ρ ν η t A v := by
  refine ⟨eval_of_reduct h M, fun hv => ?_⟩
  obtain ⟨w, hw⟩ := ht.eval_exists (Model.reduct h M) ρ ν η
  exact (eval_of_reduct h M hw).unique hv ▸ hw

/-- Truth of a well-typed sentence is invariant under reducts along extensions (the HOL
satisfaction condition, at the level of `HOLLight.Holds`). -/
theorem holds_reduct_iff {S T : HolSig} (h : S ≤ T) (M : Model.{u} T.sig)
    (ρ : TypeValuation.{u}) (ν : FreeEnv M ρ) {p : Tm} (hp : HasType S.sig [] p .bool) :
    Holds (Model.reduct h M) ρ ν p ↔ Holds M ρ ν p :=
  exists_congr fun _ => and_congr_left fun _ => eval_reduct_iff h M hp

/-- The satisfaction condition for sequents along a signature extension. -/
theorem entails_reduct_iff {S T : HolSig} (h : S ≤ T) (M : Model.{u} T.sig) (s : Seq S) :
    HOLLight.Entails M s.hyps s.concl ↔ HOLLight.Entails (Model.reduct h M) s.hyps s.concl := by
  have hyps : ∀ ρ ν, HypsTrue (Model.reduct h M) ρ ν s.hyps ↔ HypsTrue M ρ ν s.hyps :=
    fun ρ ν => forall₂_congr fun p hp => holds_reduct_iff h M ρ ν (s.typedHyps p hp)
  constructor
  · intro hE ρ ν hH
    exact (holds_reduct_iff h M ρ ν s.typing).mpr (hE ρ ν ((hyps ρ ν).mp hH))
  · intro hE ρ ν hH
    exact (holds_reduct_iff h M ρ ν s.typing).mp (hE ρ ν ((hyps ρ ν).mpr hH))

/-- Translate a quotation by keeping its syntax and precomposing its Lean
meaning with model reduct. -/
def mapQuote {S T : HolSig} (h : S ≤ T) {Γ : List Ty} {A : Ty}
    {e : Shallow.Term.{u} S.sig Γ A} (q : Shallow.Quote S.sig Γ A e) :
    Shallow.Quote T.sig Γ A (fun M ρ ν η => e (Model.reduct h M) ρ ν η) where
  term := q.term
  typing := hasType_of_le h q.typing
  eval M ρ ν η := (eval_reduct_iff h M q.typing).mp (q.eval (Model.reduct h M) ρ ν η)

/-- Interpretation commutes with signature extension even for open, non-Boolean terms. -/
theorem denote_reduct {S T : HolSig} (h : S ≤ T) (M : Model.{u} T.sig)
    (ρ : TypeValuation.{u}) (ν : FreeEnv M ρ) {Γ : List Ty} (η : BoundEnv M ρ Γ)
    {A : Ty} (t : Checked S.sig Γ A) :
    t.denote (Model.reduct h M) ρ ν η =
      (Checked.mk t.term (hasType_of_le h t.typing)).denote M ρ ν η :=
  ((eval_reduct_iff h M t.typing).mp (t.eval_denote (Model.reduct h M) ρ ν η)).unique
    (Checked.eval_denote ⟨t.term, hasType_of_le h t.typing⟩ M ρ ν η)

/-- The Lean proposition denoted by a sequent. Hypotheses and conclusion share
one valuation, and the implication must hold at *every* valuation. -/
def Seq.shallow {S : HolSig} (s : Seq S) (M : Model.{u} S.sig) : Prop :=
  ∀ ρ ν, (∀ p (hp : p ∈ s.hyps),
    Carrier.Truth ((Checked.mk p (s.typedHyps p hp)).denote M ρ ν BoundEnv.empty)) →
    Carrier.Truth ((Checked.mk s.concl s.typing).denote M ρ ν BoundEnv.empty)

end HOL

end Silmaril.Logic.Institution.Metatheory
