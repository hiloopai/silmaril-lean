module

public import Silmaril.Formats.Dasl.CallGraph.Refinement.Defs

public section

namespace Silmaril.Proofs.Formats.Dasl.CallGraph

open Silmaril.Formats.Dasl.CallGraph

variable {Call : Type} {g wide narrow widest : Graph} {model : CallModel Call} {artifact : ByteArray}

theorem prefix_covered (refines : Refines g model artifact) {calls : List Call}
    (admitted : model.admits artifact calls) :
    ∀ event ∈ model.projectTrace artifact calls, g.Covers event := by
  intro event member
  obtain ⟨call, scopedMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨inPrefix, inScope⟩ := List.mem_filter.mp scopedMember
  exact refines.covers admitted inPrefix inScope

theorem widens_covers (widen : Widens wide narrow) {event : Event} (covered : narrow.Covers event) :
    wide.Covers event := by
  obtain ⟨site, member, key, kind, allows⟩ := covered
  obtain ⟨row, inWide, sameKey, sameKind, admits⟩ := widen.contains site member
  exact ⟨row, inWide, sameKey.trans key, sameKind.trans kind, admits _ allows⟩

theorem widens_trans (outer : Widens widest wide) (inner : Widens wide narrow) : Widens widest narrow := by
  refine ⟨outer.wf, outer.provenance.trans inner.provenance, ?_⟩
  intro site inNarrow
  obtain ⟨row, inWide, key, kind, allows⟩ := inner.contains site inNarrow
  obtain ⟨last, inWidest, sameKey, sameKind, admits⟩ := outer.contains row inWide
  exact ⟨last, inWidest, sameKey.trans key, sameKind.trans kind, fun target h => admits target (allows target h)⟩

end Silmaril.Proofs.Formats.Dasl.CallGraph
