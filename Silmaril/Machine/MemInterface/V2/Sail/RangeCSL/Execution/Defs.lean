module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.SSA.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.SC.Thms

/-! # Interference at completed Sail call boundaries -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL

open Silmaril.SSA.RangeCSL

/-- Other threads use their collective frame for a finite sequence of
successful calls. Each edge is checked at the then-current machine state.
The caller's resource does not occur in the definition. -/
inductive Interference {T S V : Type} (p : Bulk.Port T S V) :
    Heap V → S → Heap V → S → Prop where
  | nil (f : Heap V) (s : S) : Interference p f s f s
  | cons {f g : Heap V} {s u z : S} (t : T) (c : Bulk.Call)
      (owns : OwnsCall f c) (ok : p.spec t c s = some (.ok c.dst, u))
      (rest : Interference p (after p.fresh c f) u g z) : Interference p f s g z

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL
