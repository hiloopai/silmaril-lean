module

public import Silmaril.Logic.SetTheory.Coding.Defs
import Silmaril.Proofs.Logic.SetTheory.Coding

@[expose] public section

/-!
# `ZFSet` meaning of the ω, pair and graph-entry formulas

Each theorem is exact (both directions) for every assignment `E` in Lean's `ZFSet`.
-/

namespace Silmaril.Logic.SetTheory.Inductive.Coding

universe u

open Formula

variable {n : Nat} (E : Fin n → ZFSet.{u})

theorem eval_isEmptyAt (x : Fin n) : (isEmptyAt x).eval E ↔ E x = ∅ :=
  Proofs.eval_isEmptyAt E x

theorem eval_isSuccAt (y x : Fin n) : (isSuccAt y x).eval E ↔ E y = SetTheory.succ (E x) :=
  Proofs.eval_isSuccAt E y x

theorem eval_isInductiveAt (y : Fin n) :
    (isInductiveAt y).eval E ↔ ∅ ∈ E y ∧ ∀ a ∈ E y, SetTheory.succ a ∈ E y :=
  Proofs.eval_isInductiveAt E y

/-- The pure membership formula `isOmegaAt x` defines exactly `ZFSet.omega`. -/
theorem eval_isOmegaAt (x : Fin n) : (isOmegaAt x).eval E ↔ E x = ZFSet.omega :=
  Proofs.eval_isOmegaAt E x

/-- `isNatAt x` defines exactly the von Neumann numerals. -/
theorem eval_isNatAt (x : Fin n) : (isNatAt x).eval E ↔ ∃ m, E x = SetTheory.numeral m :=
  Proofs.eval_isNatAt E x

theorem eval_isUPairAt (z a b : Fin n) : (isUPairAt z a b).eval E ↔ E z = {E a, E b} :=
  Proofs.eval_isUPairAt E z a b

/-- `isPairAt p a b` defines exactly Mathlib's Kuratowski pair `ZFSet.pair`. -/
theorem eval_isPairAt (p a b : Fin n) :
    (isPairAt p a b).eval E ↔ E p = ZFSet.pair (E a) (E b) :=
  Proofs.eval_isPairAt E p a b

/-- `isEntryAt f i v` says exactly that the pair `(i, v)` is a member of `f`. -/
theorem eval_isEntryAt (f i v : Fin n) :
    (isEntryAt f i v).eval E ↔ ZFSet.pair (E i) (E v) ∈ E f :=
  Proofs.eval_isEntryAt E f i v

theorem holds_omegaExists : omegaExists.holds (M := ZFSet.{u}) :=
  Proofs.holds_omegaExists

end Silmaril.Logic.SetTheory.Inductive.Coding
