module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native

/-! # Boolean query trees with effectful leaves

A native leaf calls no declared-pure primitive, but may perform requests and
continue on their replies.

- Leaf reflection (`leaf_reflect`): native terms whose runs agree, in one
  oracle model at the canonical inputs of an atomic context, are natively
  equal at `pe`. Such a term runs identically in every oracle model and in the
  code model of the all-effectful signature. There every call is a pending
  request, replies get fresh input tags, and the mixed reflection applies.
  The all-effectful equation transports to `pe`. No pure call is logged.
- End to end (`leafTree_iff`): with `PureSum pe`, an atomic bound context,
  queries on symbolic constructor arguments with distinct keys, and native
  leaves, validity of raw trees is native equality. Each assignment is
  realized by one oracle, which is fixed for the whole run.

Not covered:
- query arguments depending on earlier answers;
- leaves that call declared-pure primitives;
- sum results other than `unit + unit`, and general sum reflection.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt NoPure validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n} {A : Ty α}

/-- Native leaves reflect from one oracle run at the canonical inputs. -/
theorem leaf_reflect {o : Oracle Φ} (hΔ : Atomic Δ) {t u : Tm Empty Φ n}
    (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A) (ht : NoPure pe t)
    (hu : NoPure pe u) (h : orun pe o d (codeEnv hΔ) = orun pe o e (codeEnv hΔ)) :
    AbortEquiv pe Γ₀ Δ t u A :=
  BoolProofs.leaf_reflect hΔ d e ht hu h

/-- On raw Boolean query trees with distinct keys and native leaves, validity
is native equality. -/
theorem leafTree_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ) {k : Nat}
    (f : Fin k → Φ) (hf : ∀ i, IsPure pe (f i)) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i)))
    (hkey : Function.Injective fun i =>
      (f i, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (arg i)).eval (codeEnv hΔ))))
    (T U : QTree k (NativeLeaf Φ pe Δ A)) :
    AbortEquiv pe Γ₀ Δ (leafRaw f arg T) (leafRaw f arg U) A ↔
      ValidAt pe (leafRawDerivation f htrg arg T) (leafRawDerivation f htrg arg U) :=
  ⟨validAt_of_abortEquiv _ _, BoolProofs.leafTree_reflect hps hΔ f hf htrg arg hkey T U⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool
