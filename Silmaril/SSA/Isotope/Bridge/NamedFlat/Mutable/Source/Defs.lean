module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Version.Defs

/-! # One-register source rows

**Prefixed one-request RTL bodies** (`CFG.Body.prefixOneRequest`). Call-free
`let1`/`let2` bindings, then a one-request block `x := f(a); β` with a
call-free rest. A versioned block has this form: the packet unpacking is a
chain of `let2` reads, followed by the versioned one-request body.

**A one-register source** (`RegSource source exits r`). The checked
source-side witness for the one-register fragment. Its layout assumptions
are explicit fields:
- `hone`: every block is `y := f(a); β` with a call-free rest `β` (one
  visible request, then any pure writes, returns, branches and
  backedges);
- `hregs`: the versioner's register support (the syntactic free reads of
  the entry and the bodies) is exactly `[r]`. So `r` is the only register
  read before it is written, and every packet carries `r` alone;
- `hparam`: no block parameter is `r`. The register is never a jump
  argument, so it is not aliased;
- `entryLabel`, `hentry`, `hlookup`: the entry is `br L ()` to a block label
  `L`. This is the `unit` argument.

The fragment's typing (the `unit` arguments of internal jumps, the register
type and the payload types) is still checked on the compiled table by
`Body.check?`.
-/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL

universe v w

variable {V K : Type w} {F : Type v}

/-- **A one-request RTL body after call-free bindings.** -/
def CFG.Body.prefixOneRequest : CFG.Body V K F → Bool
  | .let1 x o β => CFG.Body.oneRequest (.let1 x o β) || (o.callFree && β.prefixOneRequest)
  | .let2 _ _ o β => o.callFree && β.prefixOneRequest
  | .term _ => false

/-- Every block of the table is a prefixed one-request body. -/
def CFG.prefixOneRequestBlocks (graph : CFG V K F) : Bool :=
  graph.blocks.all fun item => item.2.body.prefixOneRequest

end Silmaril.SSA.LambdaRTL

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL

universe v w

variable (V K : Type w) (F : Type v) [DecidableEq V] [DecidableEq K]

/-- **A one-register source**, with its layout assumptions explicit. -/
structure RegSource (source : CFG V K F) (r : V) where
  hone : source.oneRequestBlocks = true
  hregs : CFG.Cyclic.Versioning.registers source = [r]
  hparam : ∀ item ∈ source.blocks, item.2.param ≠ r
  entryLabel : K
  entryBlock : CFG.Block V K F
  hentry : source.entry = .term (.br entryLabel .unit)
  hlookup : source.blocks.lookup entryLabel = some entryBlock

end Silmaril.Isotope.Bridge.NamedFlat
