module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Example.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay

/-! # Proofs for the reordered and repeated lookups -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open MultiQuery.Example

theorem find_pure : IsPure (false : Bool) PayOp.find := rfl

theorem find_not_prod : ¬ ProdTy (instrTrg (τ := Ty Unit) PayOp.find) := id

theorem distinct_pure (i : Fin 2) : IsPure (false : Bool) (distinct i).op := by
  cases i using Fin.cases <;> exact find_pure

theorem distinct_not_prod (i : Fin 2) : ¬ ProdTy (instrTrg (τ := Ty Unit) (distinct i).op) := by
  cases i using Fin.cases <;> exact find_not_prod

theorem yxx_pure (i : Fin 3) : IsPure (false : Bool) (yxx i).op := by
  cases i using Fin.cases <;> exact find_pure

theorem yxx_not_prod (i : Fin 3) : ¬ ProdTy (instrTrg (τ := Ty Unit) (yxx i).op) := by
  cases i using Fin.cases <;> exact find_not_prod

theorem swapped_pure (i : Fin 2) : IsPure (false : Bool) (swapped i).op := by
  cases i using Fin.cases <;> exact find_pure

/-- `find x` is the last entry of `yxx`, `find y` the first. -/
def toYxx : Fin 2 → Fin 3 := Fin.cases 2 (fun _ => 0)

theorem toYxx_spec (i : Fin 2) : yxx (toYxx i) = distinct i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- Sending in order after `find x, find y` replays to `yxx`, through the
second, otherwise unused copy of `find x`. -/
theorem replay_AB :
    AbortEquiv false Γ₀ twoAtoms (bindQueries distinct sendAB) (bindQueries yxx sendAB') .unit :=
  .equiv (QueryReplayProofs.replay distinct yxx toYxx toYxx_spec distinct_pure yxx_pure
    sendABDerivation.toHasType)

theorem replay_BA :
    AbortEquiv false Γ₀ twoAtoms (bindQueries distinct sendBA) (bindQueries yxx sendBA') .unit :=
  .equiv (QueryReplayProofs.replay distinct yxx toYxx toYxx_spec distinct_pure yxx_pure
    sendBADerivation.toHasType)

/-- Across the two lists, sending in order is still separated from sending
in the reverse order. -/
theorem hetero_order_ne :
    ¬ ValidAt false (bindDerivation distinct sendABDerivation) (bindDerivation yxx sendBA'Derivation) :=
  fun h => order_ne (Bool.BoolProofs.validAt_trans h
    (validAt_of_abortEquiv _ (bindDerivation distinct sendBADerivation) replay_BA.symm))

/-- An unused pure binding of `find y` is removed natively. -/
theorem unused_equiv :
    AbortEquiv false Γ₀ twoAtoms (bindQueries onlyX sendNewest) (bindQueries swapped sendNewest₂)
      .unit :=
  .equiv (QueryReplayProofs.replay onlyX swapped (fun _ => 1) (fun _ => rfl) (fun _ => find_pure)
    swapped_pure sendNewestDerivation.toHasType)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Example.ExampleProofs
