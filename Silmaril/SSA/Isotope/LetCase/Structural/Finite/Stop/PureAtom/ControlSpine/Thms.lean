module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine

/-! # Different terminal spines below a shared control tree

`ControlTree.spine_iff` compares two programs that share a control tree of
pure sum cases and requests. The case keys must be path-distinct. At each
leaf, each program has its own terminal spine of requests and a pure
product-calling body. The two spines may differ in request operators,
counts and arguments, and arguments may use the case payloads and replies.
Valid equality then equals native equality, with no hypothesis that replies
are inhabited.

The proof extends the control-tree induction. Its premise is equal runs in
every admissible choice model compatible with the path, at every separated
environment, and is never treated as unconditional validity.
- **Leaf without environment.** Both leaves collapse natively
  (`dead_collapse`).
- **Leaf with a separated environment.** Fold the path pins into an
  admissible model there. In that model, compare the pending or returned
  heads and their symbolic arguments, cancelling at separated replies. So
  the two spines agree until both end or until a shared request whose reply
  type is empty.
- **Reflection along the agreement.**
  - Each shared request extends the path by an unpinned step and is
    cancelled at the child's own reply.
  - After an empty reply, the two different suffixes collapse natively.
  - At matching ends, leaf agreement away from the pins transfers the runs
    from the compatible model back to any admissible model, and the bodies
    reflect.

Not covered:
- query blocks scheduled inside the terminal spines (`Sched`). The extension
  needs them to avoid the pinned ancestor keys after replay;
- bodies that make requests;
- two different prefix trees.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- Completeness for a shared control tree with each program's own terminal
spines. -/
theorem spine_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T : ControlTree Φ Δ) {C : Ty α}
    (F F' : T.SpineFill C) (hk : T.KeysOK pe .root) (hF : T.SpineOK pe F)
    (hF' : T.SpineOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.spineTerm F) (T.spineTerm F') C ↔
      ValidAt pe (T.spineDerivation F) (T.spineDerivation F') :=
  ControlSpineProofs.spine_iff hps T F F' hk hF hF'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree
