module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Captures.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.RoundTrip.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Defs
import Silmaril.Proofs.SSA.LambdaRTL.CFG.Cyclic.Captures

/-! # Mutable runs with read-only captures equal lexical runs

**Theorem** (`run_readOnly_obs`). Let `C` be a set of registers such that
`ReadOnly C graph` holds:
- no instruction of the entry or of any block assigns a register in `C`;
- no block parameter is in `C`;
- every block body reads only its parameter and `C`.

Then, in every lawful Elgot monad, the actual mutable run of the table
(`CFG.Cyclic.run`, which carries its store from block to block) projects to
the lexical run (`CFG.Cyclic.runSSA`, which starts every block from the
initial store). So blocks may read captured registers, not just the entry.

**Proof.**
- *Invariant on continuations* (`body_exec_congr`): a body that assigns no
  register of `C` only continues on stores that agree with its input on
  `C`.
- *Restored step*: resetting `C` to the initial store before each mutable
  step gives the lexical step at every transfer (`stepC_encoding`).
- On transfers that hold the captures, the mutable and restored
  iterations agree. The proof is Elgot uniformity along the inclusion of
  the subtype of such transfers (`iter_step_eq_stepC`).

`readOnly_empty_iff`: `ReadOnly ∅` is exactly `PacketClosed`, so
`run_packetClosed_obs` is the case without captures. The existing theorem
is not renamed or replaced.

**Not done.** This is the mutable/lexical half. Compiled validity also
needs an elaborator that exposes captures to blocks, because `elaborate`'s
`blockNames` hides them, together with the matching `run_tree` for it.
Neither is in this file, and no compiled-validity claim is made for
block-read captures. Native RTL validity and refinement are out of scope.
-/

public section

namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Captures

open Silmaril.Elgot

universe v w

variable {V K : Type w} {F : Type v} {M : Type w → Type w} {α : Type w}
  [Monad M] [LawfulMonad M] [DecidableEq V] [DecidableEq K] [Iterate M] [LawfulElgotMonad M]

/-- **Read-only captures**: the actual mutable run projects to the lexical run. -/
theorem run_readOnly_obs (model : Model F M α) (graph : CFG V K F) (C : Finset V)
    (h : ReadOnly C graph) (input : V → α) :
    obs <$> Cyclic.run model graph input = Cyclic.runSSA model graph input :=
  Proofs.SSA.LambdaRTL.CFG.Captures.run_readOnly_obs model graph C h input

omit [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M] [DecidableEq K] in
/-- Packet closure is read-only captures with no captures. -/
theorem readOnly_empty_iff (graph : CFG V K F) :
    ReadOnly (∅ : Finset V) graph ↔ CFG.Cyclic.RoundTrip.PacketClosed graph :=
  Proofs.SSA.LambdaRTL.CFG.Captures.readOnly_empty_iff graph

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Captures
