module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Model
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Reuse

/-! # Declared-pure sum results: oracle separators and query reuse

Fix a purity test `pe` and suppose every declared-pure result is generated
from atoms, unit, products and sums (`PureSum pe`).

- Admissibility (`orun_of_validAt`): every branch-oracle model belongs to the
  unchanged repaired class at `pe`, for every oracle. A declared-pure call is
  a function of its operator and argument code, so equal queries agree; it is
  never a request.
- Native query reuse (`case_known`): inside the left branch of a case on a
  sum slot, the slot equals `inl` of the payload, and dually on the right. A
  case repeated on the same pure query therefore reduces natively.

This slice does not prove reflection for sum results. Reflection would need
request normal forms whose pure sum queries become decision nodes, and a
proof that the oracle family separates distinct decision trees. Neither is
done here. Equal validity is not claimed beyond the soundness direction.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum

open LocallyNameless (AbortEquiv Derivation Equiv HasType Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat} {A : Ty α}

theorem pureSum_of_product (hpp : PureProduct (α := α) (Φ := Φ) pe) :
    PureSum (α := α) (Φ := Φ) pe :=
  SumProofs.pureSum_of_product hpp

/-- Every branch-oracle model is in the repaired class at `pe`. -/
theorem orun_of_validAt (hps : PureSum (α := α) (Φ := Φ) pe) (o : Oracle Φ)
    {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A}
    (h : ValidAt pe d e) (ρ : BoundEnv (CVal α Φ) β) : orun pe o d ρ = orun pe o e ρ :=
  SumProofs.orun_of_validAt hps o h ρ

/-- Native equations hold in every branch-oracle model. -/
theorem orun_of_abortEquiv (hps : PureSum (α := α) (Φ := Φ) pe) (o : Oracle Φ)
    {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : AbortEquiv pe Γ₀ β t u A) (ρ : BoundEnv (CVal α Φ) β) : orun pe o d ρ = orun pe o e ρ :=
  orun_of_validAt hps o (validAt_of_abortEquiv d e h) ρ

/-- Inside a branch of a case on a sum slot, the slot is the corresponding
injection of the payload. -/
theorem case_known {Δ : BoundCtx (Ty α) n} {B C : Ty α} {M R : Tm Empty Φ (n + 2)}
    (hM : HasType Φ Γ₀ ((Δ.snoc (.coprod A B)).snoc A) M C)
    (hR : HasType Φ Γ₀ ((Δ.snoc (.coprod A B)).snoc B) R C) :
    Equiv pe Γ₀ (Δ.snoc (.coprod A B)) (.case (.bv 0) M R)
      (.case (.bv 0) (M.bsubst knownInl) (R.bsubst knownInr)) C :=
  SumProofs.case_known hM hR

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum
