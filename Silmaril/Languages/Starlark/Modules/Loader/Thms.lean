module

public import Silmaril.Languages.Starlark.Modules.Loader.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Modules.Loader.Eval

public section

namespace Silmaril.Languages.Starlark.Modules.Loader

open Functions (Program)

/-- The loader relation and denotation share the entry permits and agree on
success, typed faults, publication, and the exact reached state. -/
theorem runsWith_iff_denoteWith (program : Program) (manifest : Manifest) (available : List Nat)
    (active : List ModuleId) {α : Type} (job : Job α) (s : Session) (out : Result α) :
    RunsWith program manifest available active job s out ↔ denoteWith program manifest available active job s = out :=
  ⟨Proofs.Languages.Starlark.Modules.Loader.denote_eq_of_runsWith,
    fun h => h ▸ Proofs.Languages.Starlark.Modules.Loader.runsWith_denote program manifest available active job s⟩

/-- The loader rules give the exact result, publication cache and final state. -/
theorem runs_iff_denote (program : Program) (manifest : Manifest) (active : List ModuleId)
    {α : Type} (job : Job α) (s : Session) (out : Result α) :
    Runs program manifest active job s out ↔ denote program manifest active job s = out :=
  ⟨Proofs.Languages.Starlark.Modules.Loader.denote_eq_of_runs,
    fun h => h ▸ Proofs.Languages.Starlark.Modules.Loader.runs_denote program manifest active job s⟩

/-- A cache hit reuses publication without touching the runtime, so it
cannot duplicate any print or report events from initialization. -/
theorem load_cached (program : Program) (manifest : Manifest) (id : ModuleId) (session : Session)
    {published : Published} (cached : session.cache.lookup id = some published) :
    load program manifest id session = .ok published session := by
  rw [load, denote, denoteWith]
  simp [cached]

end Silmaril.Languages.Starlark.Modules.Loader
