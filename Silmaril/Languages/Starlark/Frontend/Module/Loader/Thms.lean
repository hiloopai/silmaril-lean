module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
public import Silmaril.Languages.Starlark.Modules.Loader.Thms
public import Silmaril.Languages.Starlark.Modules.Resolve.Capture.Trace.Published.Imports.Chain.Thms
import all Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.Loader

/-- Agreement at the existing loader boundary for a prepared text graph. -/
theorem runs_iff_load (prepared : Prepared) (id : Modules.Loader.ModuleId)
    (session : Modules.Loader.Session) (out : Modules.Loader.Result Modules.Published) :
    Modules.Loader.Runs prepared.program prepared.manifest [] (.initialize id) session out ↔
      prepared.load id session = out :=
  Modules.Loader.runs_iff_denote prepared.program prepared.manifest [] (.initialize id) session out

open Modules.Resolve.Capture.Trace.Published.Imports

/-- A checked normalized graph for the prepared manifest uses the same linked
table as the text loader. Prior requests start from an empty cache. -/
theorem checked_requests (prepared : Prepared) {origin : Functions.Program}
    (graph : Chain.Graph origin prepared.manifest) (linked : graph.linked.program = prepared.program)
    (id : Modules.Loader.ModuleId) (bound : id < prepared.manifest.size) (caller : Lists.State)
    (history : List Modules.Loader.ModuleId) (bounded : ∀ earlier ∈ history, earlier < prepared.manifest.size) :
    ∃ entered out, Chain.Requests graph history ⟨caller, []⟩ entered ∧
      Chain.TraceRun prepared.manifest id entered out ∧
      Modules.Loader.Runs prepared.program prepared.manifest [] (.initialize id) entered out ∧
      prepared.load id entered = out ∧
      Chain.Reached origin prepared.program prepared.manifest graph.exports id entered out := by
  obtain ⟨entered, requests, cache⟩ := Chain.requests graph history bounded ⟨caller, []⟩ (fun _ _ absent => nomatch absent)
  obtain ⟨out, trace, runs, meaning, reached⟩ := Chain.agrees graph id bound entered cache
  exact ⟨entered, out, requests, trace, linked ▸ runs, by simpa only [Prepared.load, linked] using meaning, linked ▸ reached⟩

/-- Successful text intake into a checked graph exposes its cold source trace
through the public UTF-8 loader entry point. -/
theorem checked_loadUtf8With {identifiers : IdentifierProfile} {sources : Array TextEntry}
    {prepared : Prepared} (intake : prepareWith identifiers sources = .ok prepared) {origin : Functions.Program}
    (graph : Chain.Graph origin prepared.manifest) (linked : graph.linked.program = prepared.program)
    (id : Modules.Loader.ModuleId) (bound : id < prepared.manifest.size) :
    ∃ out, Chain.TraceRun prepared.manifest id {} out ∧
      Modules.Loader.Runs prepared.program prepared.manifest [] (.initialize id) {} out ∧
      loadUtf8With identifiers sources id = .ok out ∧
      Chain.Reached origin prepared.program prepared.manifest graph.exports id {} out := by
  obtain ⟨out, trace, runs, meaning, reached⟩ := Chain.cold_agrees graph id bound {}
  refine ⟨out, trace, linked ▸ runs, ?_, linked ▸ reached⟩
  simpa [loadUtf8With, intake, bind, Except.bind, pure, Except.pure, Prepared.load, ← linked] using meaning

theorem checked_loadUtf8 {sources : Array TextEntry} {prepared : Prepared}
    (intake : prepare sources = .ok prepared) {origin : Functions.Program}
    (graph : Chain.Graph origin prepared.manifest) (linked : graph.linked.program = prepared.program)
    (id : Modules.Loader.ModuleId) (bound : id < prepared.manifest.size) :
    ∃ out, Chain.TraceRun prepared.manifest id {} out ∧
      Modules.Loader.Runs prepared.program prepared.manifest [] (.initialize id) {} out ∧
      loadUtf8 sources id = .ok out ∧
      Chain.Reached origin prepared.program prepared.manifest graph.exports id {} out :=
  checked_loadUtf8With (identifiers := .legacy) intake graph linked id bound

end Silmaril.Languages.Starlark.Frontend.Module.Loader
