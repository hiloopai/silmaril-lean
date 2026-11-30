module
public import Silmaril.Formats.Lemon.Table.Runtime.Emitted.Defs
import Silmaril.Proofs.Formats.Lemon.Table.Runtime.Emitted.Correctness

namespace Silmaril.Formats.Lemon.Table.Runtime.Emitted

/-- The sparse scan preserves the native signed-index and tag check at every
symbol code in the window, including misses. -/
public theorem PackedSource.window_lookup (source : PackedSource) (offset : Int) (lo hi symbol : Nat)
    (hlo : lo ≤ symbol) (hhi : symbol < hi) :
    (source.window offset lo hi).lookup symbol = source.slot offset symbol :=
  Emitted.window_lookup source offset lo hi symbol hlo hhi

/-- An emitted row's decoded cells are exactly the tagged native slots in
the terminal and goto domains. Absent and out-of-domain cells remain absent. -/
public theorem PackedSource.decodeRow_lookup (source : PackedSource) (row : PackedRow)
    (decoded : SparseRow) (good : source.decodeRow row = some decoded) (symbol : Nat) :
    decoded.cells.lookup symbol =
      (if symbol < source.terminals then source.slot row.shiftOffset symbol
       else if symbol < source.symbols.size then source.gotoCode row symbol else none).bind
         source.decode :=
  Emitted.decodeRow_lookup source row decoded good symbol

/-- The canonical fallback order preserves the push machine when the
original fallback keys are unique. -/
public theorem Snapshot.pushTable_machine {T V : Type} (snapshot : Snapshot)
    (unique : (snapshot.fallback.map Prod.fst).Nodup) (grammar : Grammar) (shiftValue : T → V) :
    (snapshot.pushTable grammar).machine shiftValue =
      (snapshot.tables.forPush grammar).machine shiftValue :=
  canonical_machine snapshot unique grammar shiftValue

end Silmaril.Formats.Lemon.Table.Runtime.Emitted
