module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive

/-! # Adaptive Boolean queries

An adaptive program binds a pure Boolean answer and computes a later query's
argument from it, as in `let b = test a in test (case b x y)`. This differs
from a fixed-key tree, whose nodes are already written as queries on fixed
keys.

- Shannon expansion (`let_expand`): a let-bound pure Boolean query equals a
  case on the query, with the bound answer replaced by a literal in each
  branch. It follows from Boolean slot extensionality, case on a literal, and
  letBeta.
- Under a literal, a dependent argument evaluates natively to a fixed
  symbolic key. Repeated expansion therefore replays an adaptive program to a
  fixed-key tree. Paths that reach the same key share one answer, merged by
  `tree_reflect`.
- Transfer (`replay_iff`): terms that natively replay to fixed-key trees with
  native leaves and distinct keys are valid-equal exactly when natively equal.

Arguments depending on effectful replies are not covered.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool

open LocallyNameless (AbortEquiv Derivation HasType Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n} {A : Ty α}

/-- Shannon expansion of a let-bound pure Boolean query. -/
theorem let_expand {q : Tm Empty Φ n} {K : Tm Empty Φ (n + 1)}
    (hq : HasType Φ Γ₀ Δ q boolTy) (hp : Pure pe q) (hK : HasType Φ Γ₀ (Δ.snoc boolTy) K A) :
    AbortEquiv pe Γ₀ Δ (.let₁ q K)
      (.case q (Tm.instantiate K (lit true)).lift (Tm.instantiate K (lit false)).lift) A :=
  BoolProofs.let_expand hq hp hK

/-- Completeness transfers along native replays to fixed-key trees. -/
theorem replay_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ) {k : Nat}
    (f : Fin k → Φ) (hf : ∀ i, IsPure pe (f i)) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i)))
    (hkey : Function.Injective fun i =>
      (f i, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (arg i)).eval (codeEnv hΔ))))
    (T U : QTree k (NativeLeaf Φ pe Δ A)) {t u : Tm Empty Φ n}
    (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A)
    (ht : AbortEquiv pe Γ₀ Δ t (leafRaw f arg T) A)
    (hu : AbortEquiv pe Γ₀ Δ u (leafRaw f arg U) A) :
    AbortEquiv pe Γ₀ Δ t u A ↔ ValidAt pe d e :=
  BoolProofs.replay_iff hps hΔ f hf htrg arg hkey T U d e ht hu

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool
