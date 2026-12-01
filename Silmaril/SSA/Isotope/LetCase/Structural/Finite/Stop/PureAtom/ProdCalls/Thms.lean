module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls

/-! # Product-calling leaves in signatures with pure sums

Under `PureSum pe` the signature may declare pure primitives with sum results.
A term satisfying `ProdCalls pe` calls only those declared-pure primitives
whose results are product-generated.

- Tag agreement (`oracleValue_prod`): at product-generated types, the
  branch-oracle answer equals the code-model answer at every depth. Both tag a
  leaf by its path, outermost step first.
- Purity monotonicity (`abortEquiv_mono`): repaired equations transport along
  any inclusion of declared-pure primitives between two purity instances.
- Leaf reflection (`prod_leaf_reflect`): product-calling terms whose runs agree
  in one oracle model, at the canonical inputs of an atomic context, are
  natively equal at `pe`.
  - Such a term runs in the oracle model exactly as in the code model of the
    restricted instance `restrictEff pe`, whose declared-pure primitives are
    the product-result ones.
  - The existing mixed reflection applies there, and `abortEquiv_mono`
    transports its equations back to `pe`.
  - No signature-wide product condition is assumed, and no pure call is
    logged.
- `prodTree_iff`: Boolean query trees with product-calling leaves and
  distinct keys are valid-equal exactly when natively equal.

Not covered: leaves calling pure primitives with sum results, sum payloads,
and queries depending on effectful replies.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n} {A : Ty α}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- At product-generated types the oracle answer is the code-model answer. -/
theorem oracleValue_prod (o : Oracle Φ) (f : Φ) {T : Ty α} (h : ProdTy T) (c : Code Φ) :
    oracleValue o f T c = pureValue T (fun _ p => Code.app f (pathTag p c)) :=
  ProdCallsProofs.oracleValue_prod o f h c

omit [HasEff Φ ε] in
/-- Repaired equations transport along an inclusion of declared-pure
primitives. -/
theorem abortEquiv_mono {ε₁ ε₂ : Type} [HasEff Φ ε₁] [HasEff Φ ε₂] {p₁ : ε₁} {p₂ : ε₂}
    (hmono : ∀ f : Φ, IsPure p₁ f → IsPure p₂ f) {a b : Tm Empty Φ n}
    (h : AbortEquiv p₁ Γ₀ Δ a b A) : AbortEquiv p₂ Γ₀ Δ a b A :=
  ProdCallsProofs.abortEquiv_mono hmono h

/-- Product-calling leaves reflect from one oracle run at the canonical
inputs. -/
theorem prod_leaf_reflect {o : Oracle Φ} (hΔ : Atomic Δ) {t u : Tm Empty Φ n}
    (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A)
    (ht : ProdCalls (α := α) pe t) (hu : ProdCalls (α := α) pe u)
    (h : orun pe o d (codeEnv hΔ) = orun pe o e (codeEnv hΔ)) : AbortEquiv pe Γ₀ Δ t u A :=
  ProdCallsProofs.prod_leaf_reflect hΔ d e ht hu h

namespace Bool

/-- Boolean query trees with product-calling leaves and distinct keys are
valid-equal exactly when natively equal. -/
theorem prodTree_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ) {k : Nat}
    (f : Fin k → Φ) (hf : ∀ i, IsPure pe (f i)) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i)))
    (hkey : Function.Injective fun i =>
      (f i, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (arg i)).eval (codeEnv hΔ))))
    (T U : QTree k (ProdLeaf Φ pe Δ A)) :
    AbortEquiv pe Γ₀ Δ (prodRaw f arg T) (prodRaw f arg U) A ↔
      ValidAt pe (prodRawDerivation f htrg arg T) (prodRawDerivation f htrg arg U) :=
  ⟨validAt_of_abortEquiv _ _, ProdCallsProofs.prodTree_reflect hps hΔ f hf htrg arg hkey T U⟩

end Bool

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
