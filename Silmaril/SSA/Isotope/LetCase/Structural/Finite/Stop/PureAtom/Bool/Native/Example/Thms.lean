module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Example

/-! # Effectful leaves under Boolean queries

`test` is a declared-pure Boolean query on two atoms. The leaves are requests:
`sendLeaf` sends an atom, and `askLeaf` asks for an atom and sends the reply.
- `complete` instantiates the reflection theorem for native leaves.
- A redundant outer query with identical effectful subtrees is removed
  natively (`bothKeys_equiv`).
- Swapping which branch makes the reply-dependent request is separated
  (`reply_ne_plain`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Example

open LocallyNameless (AbortEquiv)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := LeafOp) false := ExampleProofs.pureSum

theorem twoAtoms_atomic : Atomic twoAtoms := ExampleProofs.twoAtoms_atomic

theorem keys_injective : Function.Injective fun i : Fin 2 =>
    (ops i, encode ((Free.ofSymbol (Φ := LeafOp) (pe := false) (args i)).eval
      (codeEnv twoAtoms_atomic))) :=
  ExampleProofs.keys_injective

theorem complete (T U : QTree 2 Leaf) :
    AbortEquiv false Γ₀ twoAtoms (leafRaw ops args T) (leafRaw ops args U) (.unit : Ty Unit) ↔
      ValidAt false (leafRawDerivation ops (fun _ => rfl) args T)
        (leafRawDerivation ops (fun _ => rfl) args U) :=
  leafTree_iff pureSum twoAtoms_atomic ops (fun _ => rfl) (fun _ => rfl) args keys_injective T U

theorem bothKeys_equiv :
    AbortEquiv false Γ₀ twoAtoms (leafRaw ops args bothKeys) (leafRaw ops args askWhenFirst)
      (.unit : Ty Unit) :=
  ExampleProofs.bothKeys_equiv

theorem reply_ne_plain :
    ¬ ValidAt false (leafRawDerivation ops (fun _ => rfl) args askWhenFirst)
      (leafRawDerivation ops (fun _ => rfl) args sendWhenFirst) :=
  ExampleProofs.reply_ne_plain

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Example
