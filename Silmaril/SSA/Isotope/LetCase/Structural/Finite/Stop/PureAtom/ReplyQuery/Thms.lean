module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery

/-! # Fixed queries keyed on the reply of a shared request

- `choiceRuns_of_validAt`: validity gives equal runs in every admissible
  choice model (`ChoiceRuns`).
- `lists_reflect_runs`: the fixed-list reflection of `QueryReplay.lists_iff`
  needs only `ChoiceRuns`. It never uses validity of the parts.
- `head_cancel`: a shared effectful request head cancels.
  - From `ChoiceRuns` of `let r = g(a) in k` and `let r = g(a) in l`, each
    model gives equal runs of `k` and `l` in that same model, at every reply.
  - The choice is fixed for the whole run, and the reply is one of the run's
    outcomes. No continuation validity is inferred from a single model.
  - Separation is read back to the context before the request.
  - The lemma iterates, so several shared request heads cancel in turn.
- `request_congr`: congruence under a shared request head.
- `request_lists_iff`: two programs sharing one effectful request head
  `let r = g(a)`, where `a` is a symbolic argument and the reply is
  arbitrary, then binding possibly different lists of fixed declared-pure
  queries with non-product results and running product-calling bodies, are
  valid-equal exactly when natively equal. The query arguments may mention
  the reply `r`.

Not covered:
- requests after the first query;
- query arguments that mention earlier query answers;
- different request heads on the two sides;
- queries inside bodies or under case branches.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

theorem choiceRuns_of_validAt {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A} (h : ValidAt pe d e) :
    ChoiceRuns pe d e :=
  ReplyQueryProofs.choiceRuns_of_validAt h

/-- Fixed-list reflection from equal runs in every admissible choice model. -/
theorem lists_reflect_runs (hps : PureSum (α := α) (Φ := Φ) pe) {k k' : Nat}
    (q : Fin k → Query Φ Δ) (q' : Fin k' → Query Φ Δ)
    (hpure : ∀ i, IsPure pe (q i).op) (hT : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q i).op))
    (hpure' : ∀ i, IsPure pe (q' i).op) (hT' : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q' i).op))
    {body : Tm Empty Φ (n + k)} {body' : Tm Empty Φ (n + k')} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx Δ q) body D) (d' : Derivation Φ Γ₀ (answerCtx Δ q') body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body')
    (h : ChoiceRuns pe (bindDerivation q d) (bindDerivation q' d')) :
    AbortEquiv pe Γ₀ Δ (bindQueries q body) (bindQueries q' body') D :=
  ReplyQueryProofs.lists_reflect_runs hps q q' hpure hT hpure' hT' d d' hb hb' h

/-- A shared effectful request head cancels at every reply. -/
theorem head_cancel {g : Φ} (hg : ¬ IsPure pe g) (a : Symbol Δ (instrSrc (τ := Ty α) g))
    {k l : Tm Empty Φ (n + 1)} {A : Ty α}
    {dk : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) k A}
    {dl : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) l A}
    (h : ChoiceRuns pe (.let₁ (.op (f := g) a.derivation) dk)
      (.let₁ (.op (f := g) a.derivation) dl)) :
    ChoiceRuns pe dk dl :=
  ReplyQueryProofs.head_cancel hg a h

theorem request_congr {g : Φ} (a : Symbol Δ (instrSrc (τ := Ty α) g)) {k l : Tm Empty Φ (n + 1)}
    {A : Ty α} (h : AbortEquiv pe Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) k l A) :
    AbortEquiv pe Γ₀ Δ (.let₁ (.op g a.term) k) (.let₁ (.op g a.term) l) A :=
  ReplyQueryProofs.request_congr a h

/-- Completeness after one shared request, with queries keyed on the reply. -/
theorem request_lists_iff (hps : PureSum (α := α) (Φ := Φ) pe) {g : Φ}
    (hg : ¬ IsPure pe g) (a : Symbol Δ (instrSrc (τ := Ty α) g)) {k k' : Nat}
    (q : Fin k → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (q' : Fin k' → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (hpure : ∀ i, IsPure pe (q i).op) (hT : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q i).op))
    (hpure' : ∀ i, IsPure pe (q' i).op) (hT' : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q' i).op))
    {body : Tm Empty Φ (n + 1 + k)} {body' : Tm Empty Φ (n + 1 + k')} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx _ q) body D) (d' : Derivation Φ Γ₀ (answerCtx _ q') body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (.let₁ (.op g a.term) (bindQueries q body))
        (.let₁ (.op g a.term) (bindQueries q' body')) D ↔
      ValidAt pe (.let₁ (.op (f := g) a.derivation) (bindDerivation q d))
        (.let₁ (.op (f := g) a.derivation) (bindDerivation q' d')) :=
  ReplyQueryProofs.request_lists_iff hps hg a q q' hpure hT hpure' hT' d d' hb hb'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery
