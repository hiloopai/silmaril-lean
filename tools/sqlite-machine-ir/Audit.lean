module

import Silmaril.Machine.MachineIR.Profiles.Validate
import Silmaril.Machine.MachineIR.External.Thms
import Silmaril.Machine.MachineIR.Dispatch.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Audit the public theorem headers and the proof-carrying allocator.
Lean traverses dependencies including those in private imports. -/

open Silmaril.Machine.MachineIR

run_cmd do
  for name in [``scope_suffix, ``lower_sound, ``validate_sound, ``fetch_exact, ``checkedStep_sound,
      ``run_sound, ``integer_retirement, ``simd_retirement, ``legacy_retirement, ``run_legacy,
      ``SSA.program_typed, ``SSA.program_iff, ``Iter.program_readback,
      ``Rewrite.clear_den, ``Rewrite.normalize_eval, ``Rewrite.check_sound, ``Rewrite.propose_sound,
      ``Rewrite.select_sound, ``Rewrite.step_eq, ``Rewrite.run_sound,
      ``Dispatch.summarize_sound, ``Dispatch.fromBytes_sound, ``Dispatch.certify, ``Dispatch.backend_sound,
      ``Dispatch.step_eq, ``Dispatch.run_sound, ``Dispatch.run_legacy, ``Dispatch.program_iff,
      ``Dispatch.segments_sound, ``SQLite.length_bytes, ``SQLite.length_valid, ``SQLite.length_legacy, ``SQLite.clearEax_eq,
      ``SQLite.mutexEnter_valid, ``SQLite.mutexEnter_eval, ``SQLite.mutexEnter_fetched,
      ``Leaves.version_valid, ``Leaves.size_valid, ``Leaves.version_returns, ``Leaves.length_returns,
      ``Leaves.size_returns, ``Leaves.checked_eq, ``Profiles.length_layout, ``Profiles.load_scalar,
      ``Profiles.store_word, ``Profiles.version_profile, ``Profiles.length_profile,
      ``Profiles.size_profile, ``Profiles.enter_profile, ``Profiles.site_iff,
      ``Profiles.version?, ``Profiles.length?, ``Profiles.size?,
      ``External.malloc, ``External.free, ``External.realloc, ``External.admit_spec,
      ``External.take_exclusive, ``External.join_completed, ``External.grant_frame,
      ``External.failed_resize_preserves, ``External.segments_sound] do
    let axs ← Lean.collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} {axs}"
