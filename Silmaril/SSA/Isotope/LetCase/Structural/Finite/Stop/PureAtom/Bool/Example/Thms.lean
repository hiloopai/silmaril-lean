module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Example

/-! # Two independent Boolean queries

`test` is a declared-pure Boolean query. Key `i` asks `test` on atom slot `i`,
so the two keys are distinct (`keys_injective`).
- Testing key `0` then key `1`, or key `1` then key `0` without a redundant
  test, gives natively equal trees (`swap_equiv`).
- Branching on key `0` and branching on key `1` are separated (`first_ne_second`).
- Two keys that alias one query cannot be answered differently
  (`alias_rejected`).
- `complete` instantiates the reflection theorem for this signature.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Example

open LocallyNameless (AbortEquiv)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := BoolOp) false := ExampleProofs.pureSum

theorem twoAtoms_atomic : Atomic twoAtoms := ExampleProofs.twoAtoms_atomic

theorem keys_injective : Function.Injective fun i : Fin 2 =>
    (ops i, encode ((Free.ofSymbol (Φ := BoolOp) (pe := false) (args i)).eval
      (codeEnv twoAtoms_atomic))) :=
  ExampleProofs.keys_injective

theorem swap_equiv :
    AbortEquiv false Γ₀ twoAtoms (symRaw ops args firstThenSecond) (symRaw ops args secondThenFirst)
      (.base ()) :=
  ExampleProofs.swap_equiv

theorem complete (T U : QTree 2 Atom) :
    AbortEquiv false Γ₀ twoAtoms (symRaw ops args T) (symRaw ops args U) (.base ()) ↔
      ValidAt false (symRawDerivation ops (fun _ => rfl) args T)
        (symRawDerivation ops (fun _ => rfl) args U) :=
  symTree_iff pureSum twoAtoms_atomic ops (fun _ => rfl) (fun _ => rfl) args keys_injective T U

theorem first_ne_second :
    ¬ ValidAt false (symRawDerivation ops (fun _ => rfl) args onFirst)
      (symRawDerivation ops (fun _ => rfl) args onSecond) :=
  ExampleProofs.first_ne_second

theorem alias_rejected :
    ¬ ∃ o : Oracle BoolOp, ∀ l : Fin 2,
      o (BoolOp.test, (Code.input 0 : Code BoolOp)).1 (BoolOp.test, Code.input 0).2 =
        (fun i : Fin 2 => decide (i = 0)) l :=
  ExampleProofs.alias_rejected

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Example
