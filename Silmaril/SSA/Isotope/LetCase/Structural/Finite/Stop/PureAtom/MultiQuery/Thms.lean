module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery

/-! # A finite list of fixed declared-pure queries

Under `PureSum pe`, bind a list `q` of fixed declared-pure queries whose
results are not product-generated (for example `A + B`), then run a
product-calling body.

- Separated reflection (`reflect_separated`): product-calling terms that agree
  in some choice model at every *separated* environment, where atom slots carry
  pairwise distinct codes, are natively equal. Environments in which atoms
  coincide are not needed. This builds on the mixed reflection at arbitrary
  bound contexts, whose canonical inputs are separated and whose shape
  read-back preserves separation.
- Simultaneous pinning (`pinned_runs`): at an input where the queries have
  pairwise distinct keys (operator and argument code), one admissible choice
  model answers all of them with arbitrary values. An equal key gets one
  answer, so equal queries stay consistent.
- `queries_iff`: for a list of pairwise distinct queries bound in the same
  order on both sides, valid equality equals native equality. Distinct
  symbolic queries may alias at some inputs, for example when two atom
  slots hold the same atom. The proof uses only separated inputs, where they
  do not alias.
- Native equations for adjacent pure bindings:
  - `let_swap`: independent bindings commute.
  - `let_dup`: a repeated binding is the first one.
  With these, a list with a repeated query, or with the same queries in
  another order, can be rewritten into the form `queries_iff` covers.

Not covered:
- query arguments that mention earlier answers or effectful replies;
- bodies calling further non-product pure primitives;
- an automatic normalizer for lists with repeated or reordered queries.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery

open LocallyNameless (AbortEquiv Derivation HasType Pure Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- Product-calling terms agreeing in some choice model at every separated
environment are natively equal. -/
theorem reflect_separated {m : Nat} {Γ : BoundCtx (Ty α) m} {t u : Tm Empty Φ m} {D : Ty α}
    (d : Derivation Φ Γ₀ Γ t D) (e : Derivation Φ Γ₀ Γ u D)
    (ht : ProdCalls (α := α) pe t) (hu : ProdCalls (α := α) pe u)
    (h : ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → ∃ ch : Choice α Φ,
      mrun (choiceModel pe ch) d ρ = mrun (choiceModel pe ch) e ρ) :
    AbortEquiv pe Γ₀ Γ t u D :=
  MultiQueryProofs.branch_reflect_sep d e ht hu h

/-- One admissible choice answers queries with distinct keys arbitrarily. -/
theorem pinned_runs (hps : PureSum (α := α) (Φ := Φ) pe) {k : Nat}
    (q : Fin k → Query Φ Δ) (hpure : ∀ i, IsPure pe (q i).op)
    (hT : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q i).op))
    {body body' : Tm Empty Φ (n + k)} {D : Ty α}
    {d : Derivation Φ Γ₀ (answerCtx Δ q) body D} {d' : Derivation Φ Γ₀ (answerCtx Δ q) body' D}
    (h : ValidAt pe (bindDerivation q d) (bindDerivation q d'))
    (ρ : BoundEnv (CVal α Φ) Δ)
    (hkeys : ∀ i j, (q i).op = (q j).op →
      encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (q i).arg).eval ρ) =
        encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (q j).arg).eval ρ) → i = j)
    (v : (i : Fin k) → CVal α Φ (instrTrg (τ := Ty α) (q i).op)) :
    ∃ ch : Choice α Φ, mrun (choiceModel pe ch) d (answerEnv ρ q v) =
      mrun (choiceModel pe ch) d' (answerEnv ρ q v) :=
  MultiQueryProofs.pinned_runs hps q hpure hT h ρ hkeys v

/-- Completeness for a list of distinct fixed queries bound in the same
order. -/
theorem queries_iff (hps : PureSum (α := α) (Φ := Φ) pe) {k : Nat}
    (q : Fin k → Query Φ Δ) (hpure : ∀ i, IsPure pe (q i).op)
    (hT : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q i).op)) (hdist : Function.Injective q)
    {body body' : Tm Empty Φ (n + k)} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx Δ q) body D) (d' : Derivation Φ Γ₀ (answerCtx Δ q) body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (bindQueries q body) (bindQueries q body') D ↔
      ValidAt pe (bindDerivation q d) (bindDerivation q d') :=
  MultiQueryProofs.queries_iff hps q hpure hT hdist d d' hb hb'

/-- Independent pure bindings commute. -/
theorem let_swap {a b : Tm Empty Φ n} {k : Tm Empty Φ (n + 2)} {A B D : Ty α}
    (pa : Pure pe a) (pb : Pure pe b) (ta : HasType Φ Γ₀ Δ a A) (tb : HasType Φ Γ₀ Δ b B)
    (tk : HasType Φ Γ₀ ((Δ.snoc A).snoc B) k D) :
    AbortEquiv pe Γ₀ Δ (.let₁ a (.let₁ (b.rename Fin.succ) k))
      (.let₁ b (.let₁ (a.rename Fin.succ) (k.rename (swapTwo n)))) D :=
  .equiv (MultiQueryProofs.let_swap pa pb ta tb tk)

/-- A repeated pure binding is the first one. -/
theorem let_dup {a : Tm Empty Φ n} {k : Tm Empty Φ (n + 2)} {A D : Ty α}
    (pa : Pure pe a) (ta : HasType Φ Γ₀ Δ a A) (tk : HasType Φ Γ₀ ((Δ.snoc A).snoc A) k D) :
    AbortEquiv pe Γ₀ Δ (.let₁ a (.let₁ (a.rename Fin.succ) k))
      (.let₁ a (k.rename (mergeTwo n))) D :=
  .equiv (MultiQueryProofs.let_dup pa ta tk)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery
