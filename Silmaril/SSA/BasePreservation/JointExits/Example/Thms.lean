module

public import Silmaril.SSA.BasePreservation.JointExits.Example.Defs
public import Silmaril.SSA.BasePreservation.JointExits.Inline.Thms
public import Silmaril.SSA.BasePreservation.ObservedBlock.Example.Thms
import Silmaril.Proofs.SSA.BasePreservation.JointExits.Example

/-! # One isolated output and arbitrary continuations

New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/inline-loss.md`. -/

public section

namespace SSA.BasePreservation.JointExits
open Ref Nom SSA.Std BaseStructure Standard Escape SepAlg ObservedBlock.Example
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N]

/-- The total, nonblocking shifted premise holds. -/
theorem inline_trial (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    Proven (ProtectedNames.trial (inlined N k)) :=
  Proofs.inline_trial N k

/-- At every added address the inline observation offers both ownerships. -/
theorem inline_exposes (k : ℕ) (γ : (model N).env Params) (z : N) (hz : z ∉ supp γ) :
    Exposes γ.2 z (inlined N k).c γ :=
  Proofs.inline_exposes k γ z hz

/-- No total postcomposition can satisfy any one-name replacement premise. -/
theorem cannot_normalize {A : sig.Ty} (k : ℕ) (t : RTm (model N) (Addr :: Params) (.arr A) (.lab (.arr .unit)))
    {Q : Assn (model N) (A :: Addr :: Addr :: Params)} (hq : NoChoice Q) (ε : Fx) :
    ¬ Proven (.reg .tot (.arr A (freshExit Q) .one) (.slet t (inlined N k).c.wk)
      ((input N).wk.and .fresh) ε) :=
  Proofs.cannot_normalize k t hq ε

/-- Weakening preserves the semantic equation on all framed inputs. -/
theorem inline_valid (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    (wk Addr (ProducerTest.equation (inlined N k))).Valid :=
  Weakening.valid_wk (heapSubst N)
    (Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid (fun _ _ _ _ h => h.elim)
      (ProducerTest.before (ProtectedNames.original (inline_trial N k)))) Addr

/-- The exact shifted comparison is equivalent to inlining the existing block
in the shifted context. Neither implication assumes contextual β. -/
theorem inline_iff (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    Proven (ProducerTest.fresh (inlined N k)) ↔
      Proven (.eqReg (.arr .unit .top .one) (inlined N k).c.wk (code N k).c.wk
        (((input N).wk (A := Addr)).and Assn.fresh)) :=
  ⟨fun h => .transReg h (.symmReg (comparison N k)), fun h => .transReg h (comparison N k)⟩

end SSA.BasePreservation.JointExits
