module

public import Silmaril.Logic.Lem.Library.Collections.Client.Thms
public import Silmaril.Logic.Lem.Standard.Thms

namespace Silmaril.Logic.Lem.Library.Collections.Ordered.Proofs
open Core Elaboration

public theorem isabelle_import {ss} (d : Standard.Linked .isabelle ss)
    (job : d.development.files.jobs.any (Client.installs .ordered)) :
    ∃ off, Realized .ordered (d.prepared.carriers.ordered off) d.development.world.frame := by
  obtain ⟨f, found, yes⟩ := Client.realized d job
  cases e : d.prepared.collections? with
  | none => rw [d.prepared.collections_none e] at found; cases found
  | some m =>
    rw [d.prepared.collections_eq e] at found
    change (m.off _ .ordered).map d.prepared.carriers.ordered = some f at found
    obtain ⟨off, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨off, yes⟩

end Silmaril.Logic.Lem.Library.Collections.Ordered.Proofs
