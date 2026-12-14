module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Projection
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Graph.Projection

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Projection
open Vex
open Codec (Layout State)

public theorem sound {ctx fuel g src h dst}
    (ok : certify ctx fuel g src = some (h,dst)) :
    Graph.normalize g fuel = .ok h ∧ Normalize.normalize src = some dst ∧
      agrees ctx g h src dst :=
  Proofs.sound ok

public theorem disjoint {ctx fuel g src h dst}
    (ok : certify ctx fuel g src = some (h,dst))
    {p s : Node} (hp : p ∈ h.nodes) (hs : s ∈ h.nodes) (lt : p.addr < s.addr) :
    p.key.1 ≤ s.addr :=
  Proofs.disjoint ok hp hs lt

public theorem result_iff {ctx fuel g src h dst}
    (ok : certify ctx fuel g src = some (h,dst))
    (m : Mode) (l : Layout) (pc : Nat) (u : Guest) (s : State)
    (r : Except Fault (Guest × State)) (hr : r ≠ .error .exhausted) :
    (∃ f, execute m src l f pc u s = r) ↔ (∃ k, execute m dst l k pc u s = r) :=
  Normalize.checked_result_iff m l (sound ok).2.1 (sound ok).2.2.2.2.2 pc u s r hr

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Projection
