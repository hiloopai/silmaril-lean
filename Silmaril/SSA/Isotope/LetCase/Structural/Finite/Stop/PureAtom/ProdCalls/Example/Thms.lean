module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Example

/-! # A pure Boolean query over leaves calling a pure product primitive

`MixOp` declares `test : atom → unit + unit` and `split : atom → atom × atom`
pure, and `send` effectful.
- The signature satisfies `PureSum` (`pureSum`) but not the product condition
  (`not_pureProduct`).
- The leaves split the atom and send one component of the product.
- `complete` is the reflection theorem for this signature.
- A redundant query with equal branches is removed natively
  (`constant_equiv`).
- Exchanging the leaves is separated (`swap_ne`): the two components of
  `split`'s answer are distinct codes.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Example

open LocallyNameless (AbortEquiv)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open _root_.Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool
  (QTree prodRaw prodRawDerivation prodTree_iff)

theorem pureSum : PureSum (α := Unit) (Φ := MixOp) false := ExampleProofs.pureSum

theorem not_pureProduct : ¬ PureProduct (α := Unit) (Φ := MixOp) false :=
  ExampleProofs.not_pureProduct

theorem oneAtom_atomic : Atomic oneAtom := ExampleProofs.oneAtom_atomic

theorem complete (T U : QTree 1 Leaf) :
    AbortEquiv false Γ₀ oneAtom (prodRaw ops args T) (prodRaw ops args U) .unit ↔
      ValidAt false (prodRawDerivation ops (fun _ => rfl) args T)
        (prodRawDerivation ops (fun _ => rfl) args U) :=
  prodTree_iff pureSum oneAtom_atomic ops (fun _ => rfl) (fun _ => rfl) args
    ExampleProofs.keys_injective T U

theorem constant_equiv :
    AbortEquiv false Γ₀ oneAtom (prodRaw ops args constant) sendFirst.term .unit :=
  ExampleProofs.constant_equiv

theorem swap_ne :
    ¬ ValidAt false (prodRawDerivation ops (fun _ => rfl) args firstWhen)
      (prodRawDerivation ops (fun _ => rfl) args secondWhen) :=
  ExampleProofs.swap_ne

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Example
