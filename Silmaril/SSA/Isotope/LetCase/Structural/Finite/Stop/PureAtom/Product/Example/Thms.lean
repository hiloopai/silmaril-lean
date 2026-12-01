module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Product.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Product.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Product.Example

/-! # Product and unit pure results together

`split : atom → atom × (unit × atom)` and `note : atom → unit` are declared
pure in one signature (`pureProduct`), and completeness applies to it
(`complete`).
- Sending the first atom of `split a` is separated from sending its last atom:
  leaf codes record their projection paths.
- Noting an atom and discarding the unit result is erased natively, so the
  unit component has no observable code.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Product.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureProduct : PureProduct (α := Unit) (Φ := ProdOp) false :=
  ExampleProofs.pureProduct

theorem complete {n : Nat} {Γ : BoundCtx (Ty Unit) n} {t u : Tm Empty ProdOp n} {A : Ty Unit}
    (d : Derivation ProdOp Γ₀ Γ t A) (e : Derivation ProdOp Γ₀ Γ u A) :
    AbortEquiv false Γ₀ Γ t u A ↔ ValidAt false d e :=
  abortEquiv_iff_validAt pureProduct d e

theorem leaf_ne : ¬ ValidAt false (sendDerivation leftLeaf) (sendDerivation rightLeaf) :=
  ExampleProofs.leaf_ne

theorem leaf_not_abortEquiv :
    ¬ AbortEquiv false Γ₀ oneAtom (.op .send leftLeaf.term) (.op .send rightLeaf.term) .unit :=
  fun h => leaf_ne ((complete _ _).mp h)

theorem note_erased (v : Value) :
    AbortEquiv false Γ₀ oneAtom (noteThenSend v) (.op .send v.term) .unit :=
  ExampleProofs.note_erased v

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Product.Example
