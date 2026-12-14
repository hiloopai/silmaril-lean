module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Projection

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Projection.Proofs

public theorem sound {ctx fuel g src h dst}
    (ok : certify ctx fuel g src = some (h,dst)) :
    Graph.normalize g fuel = .ok h ∧ Normalize.normalize src = some dst ∧
      agrees ctx g h src dst := by
  unfold certify at ok
  split at ok
  · split at ok
    · cases ok
      exact ⟨by assumption, by assumption, by assumption⟩
    · contradiction
  · contradiction

public theorem disjoint {ctx fuel g src h dst}
    (ok : certify ctx fuel g src = some (h,dst))
    {p s : Node} (hp : p ∈ h.nodes) (hs : s ∈ h.nodes) (lt : p.addr < s.addr) :
    p.key.1 ≤ s.addr := by
  obtain ⟨_, norm, _, spansOut, _⟩ := sound ok
  obtain ⟨b, hb, _, _, start, stop, _⟩ := spansOut.2.1 p hp
  obtain ⟨c, hc, _, _, next, _⟩ := spansOut.2.1 s hs
  obtain ⟨e, he, le⟩ := Normalize.disjoint norm hb hc (by omega)
  rw [stop] at he
  cases he
  omega

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Projection.Proofs
