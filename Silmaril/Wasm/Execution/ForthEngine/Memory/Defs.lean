module

public import Silmaril.Wasm.Execution.ForthEngine.Memory.Pages
public import Silmaril.Wasm.Execution.Core.Store

/-! # Representation of the Forth engine's private memory32 -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Memory

/-- Exact agreement on allocated four-byte cells. The rest of the
abstract image is zero. Thus adding zeroed pages preserves the image. -/
structure Rep (mi : Core.MemInst) (im : Image) : Prop where
  mem32 : mi.type.address = .i32
  size : mi.bytes.size = mi.pages * 65536
  positive : 1 ≤ mi.pages
  limit : mi.pages ≤ 65536
  load {loc : Loc} : loc.fits mi.pages → Execution.Memory.load mi.bytes loc.address 4 = some (im loc)
  zero {loc : Loc} : ¬ loc.fits mi.pages → im loc = 0

/-- Both limits that Core checks. Allocation policy is separate. -/
def CanGrow (mi : Core.MemInst) (delta : Nat) : Prop :=
  mi.pages + delta ≤ 65536 ∧ ∀ j, mi.type.limits.max = some j → mi.pages + delta ≤ j.val

end Silmaril.Wasm.Execution.ForthEngine.Memory
