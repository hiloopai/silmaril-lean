module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Defs
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks
open Core.Closure Core.Closure.Executor Core.Closure.Executor.ClassStatement

/-- Both directions at the bounded hook-execution boundary, with exact events
and residual state, including fault and exhaustion states. -/
theorem prefix_iff {table : CodeTable} {globals : GlobalLookup} {fuel source events final} :
    Prefix table globals fuel source events final ↔
      runPrefixWith table globals .stock fuel source = (events, final) :=
  ⟨Proofs.prefix_sound, fun h => h ▸ Proofs.prefix_complete table globals fuel source⟩

/-- Independent allocation-hook rejection implies the actual captured runner
observation. The successful prefix service checks remain explicit hypotheses. -/
theorem allocation_rejection {space : Namespace} {context : CallContext} {plan : Plan}
    (prefix : CheckedPrefix space context plan) {events : List Event} {error : RuntimeError} {heap : Heap}
    (derivation : RejectsAllocation space context plan prefix events error heap) :
    runPreparedClass space context plan = (events, .error (.rejected .allocate (.defined error)) heap) :=
  Proofs.allocation_rejection prefix derivation

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks
