module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Model

/-! # Reflection for finite Boolean pure query trees

A Boolean query is a pure term of type `unit + unit`. Raw query trees case on
the query terms. Distinct raw trees are not always separable: independent
queries commute, a case with equal leaves collapses, and a repeated query is
specialized by its earlier answer. These are the native equations
`query_interchange`, `query_constant` and `query_repeat`.

- Truth tables reflect natively at any purity test.
  - `bool_ext` is extensionality for one Boolean slot.
  - `truth_table` extends it to `k` slots.
  - `tree_reflect`: raw trees over pure queries whose selected leaves agree
    under every assignment are equal by `AbortEquiv pe`. The proof evaluates
    the slot body under literals and substitutes the pure queries into the
    slots.
- Independent assignment. In the branch-oracle models, distinct query keys
  (operator, argument code) can be assigned any answers (`realize`). Aliased
  keys cannot be separated (`not_realize_alias`).
- End to end (`symTree_iff`). The setting is `PureSum pe`, an atomic bound
  context, queries on symbolic constructor arguments with distinct keys at
  the canonical inputs, and symbolic-value leaves. There, validity of raw
  trees is native equality.

Not covered: query arguments that depend on earlier answers, leaves with
requests or further queries (their per-assignment equality would need leaf
reflection inside the oracle models), and sum results other than `unit +
unit`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool

open LocallyNameless (AbortEquiv Derivation HasType Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n} {A : Ty α}

/-- Extensionality for one Boolean slot. -/
theorem bool_ext {D : Ty α} {t u : Tm Empty Φ (n + 1)}
    (dt : HasType Φ Γ₀ (Δ.snoc boolTy) t D) (du : HasType Φ Γ₀ (Δ.snoc boolTy) u D)
    (h : ∀ b : Bool, AbortEquiv pe Γ₀ Δ (Tm.instantiate t (lit b)) (Tm.instantiate u (lit b)) D) :
    AbortEquiv pe Γ₀ (Δ.snoc boolTy) t u D :=
  BoolProofs.bool_ext dt du h

/-- Equality under every literal assignment of `k` Boolean slots reflects. -/
theorem truth_table (k : Nat) {t u : Tm Empty Φ (n + k)}
    (dt : HasType Φ Γ₀ (boolCtx Δ k) t A) (du : HasType Φ Γ₀ (boolCtx Δ k) u A)
    (h : ∀ σ : Fin k → Bool,
      AbortEquiv pe Γ₀ Δ (t.bsubst (litSubst σ)) (u.bsubst (litSubst σ)) A) :
    AbortEquiv pe Γ₀ (boolCtx Δ k) t u A :=
  BoolProofs.truth_table k dt du h

/-- Raw query trees whose selected leaves agree under every assignment are
natively equal. -/
theorem tree_reflect {k : Nat} {qs : Fin k → Tm Empty Φ n}
    (hq : ∀ i, HasType Φ Γ₀ Δ (qs i) boolTy) (hp : ∀ i, Pure pe (qs i))
    {T U : QTree k (Tm Empty Φ n)} (hT : T.Typed Δ A) (hU : U.Typed Δ A)
    (h : ∀ σ : Fin k → Bool, AbortEquiv pe Γ₀ Δ (T.select σ) (U.select σ) A) :
    AbortEquiv pe Γ₀ Δ (T.raw qs) (U.raw qs) A :=
  BoolProofs.tree_reflect hq hp hT hU h

/-- Two pure Boolean queries commute. -/
theorem query_interchange {qs : Fin 2 → Tm Empty Φ n}
    (hq : ∀ i, HasType Φ Γ₀ Δ (qs i) boolTy) (hp : ∀ i, Pure pe (qs i))
    {a b c d : Tm Empty Φ n} (ha : HasType Φ Γ₀ Δ a A) (hb : HasType Φ Γ₀ Δ b A)
    (hc : HasType Φ Γ₀ Δ c A) (hd : HasType Φ Γ₀ Δ d A) :
    AbortEquiv pe Γ₀ Δ
      ((QTree.node 0 (.node 1 (.leaf a) (.leaf b)) (.node 1 (.leaf c) (.leaf d))).raw qs)
      ((QTree.node 1 (.node 0 (.leaf a) (.leaf c)) (.node 0 (.leaf b) (.leaf d))).raw qs) A :=
  BoolProofs.query_interchange hq hp ha hb hc hd

/-- A pure Boolean query with equal branches is redundant. -/
theorem query_constant {qs : Fin 1 → Tm Empty Φ n}
    (hq : ∀ i, HasType Φ Γ₀ Δ (qs i) boolTy) (hp : ∀ i, Pure pe (qs i))
    {a : Tm Empty Φ n} (ha : HasType Φ Γ₀ Δ a A) :
    AbortEquiv pe Γ₀ Δ ((QTree.node 0 (.leaf a) (.leaf a)).raw qs) ((QTree.leaf a).raw qs) A :=
  BoolProofs.query_constant hq hp ha

/-- A pure Boolean query repeated inside its own branch is specialized. -/
theorem query_repeat {qs : Fin 1 → Tm Empty Φ n}
    (hq : ∀ i, HasType Φ Γ₀ Δ (qs i) boolTy) (hp : ∀ i, Pure pe (qs i))
    {a b c : Tm Empty Φ n} (ha : HasType Φ Γ₀ Δ a A) (hb : HasType Φ Γ₀ Δ b A)
    (hc : HasType Φ Γ₀ Δ c A) :
    AbortEquiv pe Γ₀ Δ ((QTree.node 0 (.node 0 (.leaf a) (.leaf b)) (.leaf c)).raw qs)
      ((QTree.node 0 (.leaf a) (.leaf c)).raw qs) A :=
  BoolProofs.query_repeat hq hp ha hb hc

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Distinct query keys can be assigned independently by one oracle. -/
theorem realize {k : Nat} (keys : Fin k → Φ × Code Φ) (hinj : Function.Injective keys)
    (σ : Fin k → Bool) : ∃ o : Oracle Φ, ∀ i, o (keys i).1 (keys i).2 = σ i :=
  BoolProofs.realize keys hinj σ

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Aliased keys cannot be assigned different answers. -/
theorem not_realize_alias {k : Nat} (keys : Fin k → Φ × Code Φ) {i j : Fin k}
    (same : keys i = keys j) {σ : Fin k → Bool} (hσ : σ i ≠ σ j) :
    ¬ ∃ o : Oracle Φ, ∀ l, o (keys l).1 (keys l).2 = σ l :=
  BoolProofs.not_realize_alias keys same hσ

/-- On raw Boolean query trees with distinct keys and symbolic-value leaves,
validity is native equality. -/
theorem symTree_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ) {k : Nat}
    (f : Fin k → Φ) (hf : ∀ i, IsPure pe (f i)) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i)))
    (hkey : Function.Injective fun i =>
      (f i, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (arg i)).eval (codeEnv hΔ))))
    (T U : QTree k (Symbol Δ A)) :
    AbortEquiv pe Γ₀ Δ (symRaw f arg T) (symRaw f arg U) A ↔
      ValidAt pe (symRawDerivation f htrg arg T) (symRawDerivation f htrg arg U) :=
  ⟨validAt_of_abortEquiv _ _, BoolProofs.symTree_reflect hps hΔ f hf htrg arg hkey T U⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool
