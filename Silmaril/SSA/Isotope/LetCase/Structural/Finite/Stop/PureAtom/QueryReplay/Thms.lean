module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay

/-! # Two programs binding different lists of fixed pure queries

- `bind_beta`: binding a list of declared-pure queries is natively the
  substitution `querySubst` of each answer by its query term. It is one
  `letBeta` per binding.
- `replay`: if every query of `q` occurs in `K` along `σ`
  (`K (σ i) = q i`), binding `q` replays natively to binding `K` with the
  body renamed by `selectSlots K σ`. The proof equates both sides with the
  same substitution, not a sequence of swaps. It covers:
  - removal of unused pure bindings, since entries of `K` outside the image
    of `σ` disappear;
  - duplication, since two entries of `q` may select one entry of `K`;
  - any reordering.
  `K` need not be duplicate-free.
- `common_keys`: any two lists are covered by one list of pairwise distinct
  queries. The construction is classical, deduplicating the concatenation.
- `lists_iff`: two programs, each binding its own list of fixed
  declared-pure queries with non-product results and then running a
  product-calling body, are valid-equal exactly when natively equal. The lists
  may differ in order, repeat queries, or contain queries absent from the
  other.
  - Both programs replay natively to the common list.
  - Validity transfers along those replays.
  - `MultiQuery.queries_iff` then applies. It uses only separated inputs and
    assumes no global non-aliasing.

Not covered:
- query arguments that mention earlier answers (adaptive keys);
- queries inside bodies or under case branches;
- queries depending on effectful replies.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay

open LocallyNameless (AbortEquiv Derivation HasType Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- Binding pure queries is natively the substitution of their terms. -/
theorem bind_beta {k : Nat} (q : Fin k → Query Φ Δ) (hpure : ∀ i, IsPure pe (q i).op)
    {body : Tm Empty Φ (n + k)} {D : Ty α} (tb : HasType Φ Γ₀ (answerCtx Δ q) body D) :
    AbortEquiv pe Γ₀ Δ (bindQueries q body) (body.bsubst (querySubst q)) D :=
  .equiv (QueryReplayProofs.bind_beta q hpure tb)

/-- Native replay of one list of pure queries into another containing it. -/
theorem replay {k m : Nat} (q : Fin k → Query Φ Δ) (K : Fin m → Query Φ Δ) (σ : Fin k → Fin m)
    (hσ : ∀ i, K (σ i) = q i) (hpq : ∀ i, IsPure pe (q i).op) (hpK : ∀ j, IsPure pe (K j).op)
    {body : Tm Empty Φ (n + k)} {D : Ty α} (tb : HasType Φ Γ₀ (answerCtx Δ q) body D) :
    AbortEquiv pe Γ₀ Δ (bindQueries q body) (bindQueries K (body.rename (selectSlots K σ))) D :=
  .equiv (QueryReplayProofs.replay q K σ hσ hpq hpK tb)

/-- A common list of distinct queries covering two lists. -/
theorem common_keys {k k' : Nat} (q : Fin k → Query Φ Δ) (q' : Fin k' → Query Φ Δ) :
    ∃ (m : Nat) (K : Fin m → Query Φ Δ) (σ : Fin k → Fin m) (σ' : Fin k' → Fin m),
      Function.Injective K ∧ (∀ i, K (σ i) = q i) ∧ (∀ i, K (σ' i) = q' i) ∧
        ∀ j, (∃ i, q i = K j) ∨ (∃ i, q' i = K j) :=
  QueryReplayProofs.common_keys q q'

/-- Completeness for two arbitrary lists of fixed queries. -/
theorem lists_iff (hps : PureSum (α := α) (Φ := Φ) pe) {k k' : Nat}
    (q : Fin k → Query Φ Δ) (q' : Fin k' → Query Φ Δ)
    (hpure : ∀ i, IsPure pe (q i).op) (hT : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q i).op))
    (hpure' : ∀ i, IsPure pe (q' i).op) (hT' : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q' i).op))
    {body : Tm Empty Φ (n + k)} {body' : Tm Empty Φ (n + k')} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx Δ q) body D) (d' : Derivation Φ Γ₀ (answerCtx Δ q') body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (bindQueries q body) (bindQueries q' body') D ↔
      ValidAt pe (bindDerivation q d) (bindDerivation q' d') :=
  QueryReplayProofs.lists_iff hps q q' hpure hT hpure' hT' d d' hb hb'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay
