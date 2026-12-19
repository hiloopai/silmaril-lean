module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Stopping.Defs
public import Silmaril.SSA.ThreadLaws.ChildStops.Defs

/-! A tree criterion for the live workers of Neel Krishnaswami's SSA-v2
pool. See [the notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md). -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer

open Designated.SC.Std

variable {A X : Type} [DecidableEq A] [Infinite A]

/-- Every fork subtree sends its child along a well-founded tree of
base operations to stop. The parent can run indefinitely. -/
def StoppingForks (c : (thr A).Tr X) : Prop :=
  ∃ H : (thr A).Tr X → Prop, H c ∧ ∀ α κ, H (Tree.node α κ) →
    ∀ r, H (κ r) ∧ (Tree.IsChild ⟨α, r⟩ → BaseToStop (κ r))

end SSA.LoopConversion.SilentTransfer
