module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Defs

/-! # Silent forwarding rows between visible one-request blocks

**Rows.** Each block is either
- *visible*: one request followed by a call-free rest (`Body.oneRequest`);
- *silent*: call-free (`Body.callFree`). A silent block makes no request. It
  computes with pure operands (`let`, `let₂`, injections, `case`) and jumps,
  forwarding its argument and, through the versioner's packets, every current
  register value. Silent blocks may write registers.

**Termination certificate** (`rank`). A silent block jumps only to visible
blocks, exits, and silent blocks of strictly smaller rank. A silent cycle has
no rank, so it is never treated as terminating.

**The source witness** (`SilentSource source regs p rank`): the shape of
#8306 (`ArgsShape`: one shared formal `p`, the ordered register layout), the
row classification and the ranking, and the external entry `br L p` to a
visible block.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL

universe w

variable (V K : Type w) (F : Type) [DecidableEq V] [DecidableEq K] {α : Type}

/-- **A source with ranked silent forwarding rows.** -/
structure SilentSource (source : CFG V K F) (regs : List (V × Ty α)) (p : V) (rank : K → Nat) extends
    ArgsShape V K F source regs p where
  hrow : ∀ item ∈ source.blocks, item.2.body.oneRequest = true ∨ item.2.body.callFree = true
  hrank : ∀ item ∈ source.blocks, item.2.body.callFree = true → ∀ ℓ ∈ item.2.body.targets,
    ∀ item' ∈ source.blocks, item'.1 = ℓ → item'.2.body.callFree = true → rank ℓ < rank item.1
  entryLabel : K
  entryBlock : CFG.Block V K F
  hentry : source.entry = .term (.br entryLabel (.var p))
  hlookup : source.blocks.lookup entryLabel = some entryBlock
  hvisEntry : ∀ item ∈ source.blocks, item.1 = entryLabel → item.2.body.oneRequest = true

end Silmaril.Isotope.Bridge.NamedFlat
