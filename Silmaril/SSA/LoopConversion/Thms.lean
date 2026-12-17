module

public import Silmaril.SSA.LoopConversion.Standard.Thms
public import Silmaril.SSA.LoopConversion.Reset.Thms
public import Silmaril.SSA.LoopConversion.Cuts.Thms
public import Silmaril.SSA.LoopConversion.Backup.Thms
public import Silmaril.SSA.LoopConversion.Alternatives.Thms
public import Silmaril.SSA.LoopConversion.Flush.Thms
public import Silmaril.SSA.LoopConversion.Flush.Choice.Thms
public import Silmaril.SSA.LoopConversion.Range.Thms

/-!
# Silent loop conversion on an owned footprint

Case (c) of Neel Krishnaswami's *ssa-v2*. See
`docs/ssa/ssa-v2/comparisons/loop-conversion.md` for the exact fragment
of the run order, examples and limits.
-/
