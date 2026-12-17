module

public import Silmaril.SSA.RunEffects.DetSeq.Defs
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
import Silmaril.Proofs.SSA.RunEffects.DetSeq.Heap

/-!
# Replayability of the standard heap, including ghost observations

Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2* effect clause
at `d3fc7e26a9140566dfc09284fab29b798806d60e`,
`notes/concurrent/invariant-safety.md` §§7.3 and 7.10.
See `docs/ssa/ssa-v2/deterministic-sequencing.md`.
-/

public section

namespace SSA.RunEffects.DetSeq

open Designated.SC.Std

/-- Reads, flips and permitted ghost actions need no replay. An allocation
exposes the fresh name in its reply. Writes and frees introduce no names. -/
theorem standard_replayable {A : Type} [DecidableEq A] [Infinite A] : Replayable (model A).Mt :=
  Proofs.standard_replayable

end SSA.RunEffects.DetSeq
