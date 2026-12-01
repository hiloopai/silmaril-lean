module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Example.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive.Example

/-! # An adaptive query switching between two atoms

`adaptive` asks `b = test a`, then `test (if b then x else y)`, and on a
negative answer asks `test x`.
- It replays natively to the fixed-key tree `cofactored` on keys `test a`,
  `test x`, `test y` (`adaptive_replay`). The second query's argument is
  specialized under each answer to `x` or to `y`.
- On the `b` path `test x` is asked twice. The repeated key keeps one answer,
  and the tree merges to `merged` (`shared_key`).
- The three keys are distinct (`keys_injective`). So the program is
  valid-equal to a fixed-key tree exactly when natively equal
  (`adaptive_iff`), and it is valid-equal to `merged` (`adaptive_valid`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive.Example

open LocallyNameless (AbortEquiv Refinement)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem adaptive_replay :
    AbortEquiv false Γ₀ threeAtoms adaptive (leafRaw ops args cofactored) .unit :=
  ExampleProofs.adaptive_replay

theorem shared_key :
    AbortEquiv false Γ₀ threeAtoms (leafRaw ops args cofactored) (leafRaw ops args merged) .unit :=
  ExampleProofs.shared_key

theorem threeAtoms_atomic : Atomic threeAtoms := ExampleProofs.threeAtoms_atomic

theorem keys_injective : Function.Injective fun i : Fin 3 =>
    (ops i, encode ((Free.ofSymbol (Φ := Native.Example.LeafOp) (pe := false) (args i)).eval
      (codeEnv threeAtoms_atomic))) :=
  ExampleProofs.keys_injective

theorem adaptive_iff (V : QTree 3 Leaf) :
    AbortEquiv false Γ₀ threeAtoms adaptive (leafRaw ops args V) .unit ↔
      ValidAt false adaptiveDerivation (leafRawDerivation ops (fun _ => rfl) args V) :=
  replay_iff Native.Example.pureSum threeAtoms_atomic ops (fun _ => rfl) (fun _ => rfl) args
    keys_injective cofactored V _ _ adaptive_replay
    (Refinement.refl (leafRawDerivation ops (fun _ => rfl) args V).toHasType)

theorem adaptive_valid :
    ValidAt false adaptiveDerivation (leafRawDerivation ops (fun _ => rfl) args merged) :=
  (adaptive_iff merged).mp (adaptive_replay.trans shared_key)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive.Example
