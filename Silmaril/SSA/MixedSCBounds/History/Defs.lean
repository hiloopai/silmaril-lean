module

public import Silmaril.SSA.MixedSCBounds.Trail.Thms

@[expose] public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV

abbrev Logs (𝔸 : Type) := FMap 𝔸 (Excl (Trail 𝔸))

variable {𝔸 : Type}

noncomputable def logs (m : Mem 𝔸) : Logs 𝔸 :=
  ⟨m.dom, fun l => (m.val l).map fun h => ⟨Trail.ofHist h.val⟩, fun l => by
    rw [m.hdom, ne_eq, ne_eq, Option.map_eq_none_iff]⟩

def lastHeap (a : Logs 𝔸) : Heap 𝔸 :=
  ⟨a.dom, fun l => (a.val l).map fun r => r.val.last, fun l => by
    rw [a.hdom, ne_eq, ne_eq, Option.map_eq_none_iff]⟩

theorem logs_some {m : Mem 𝔸} {l : 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩) :
    (logs m).val l = some ⟨Trail.ofHist h⟩ := by simp [logs, e]

end Silmaril.SSA.MixedSCBounds
