module

import Silmaril.Logic.Lem.Scheduling.Standard
import Silmaril.Logic.Lem.Scheduling.Examples
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Elaboration.Scheduling

run_elab do
  for name in [``ready_iff, ``validateAgainst_iff, ``Closed.perm, ``Acyclic.subset, ``ordered_permutation_iff,
      ``Located.perm, ``pull_complete, ``pickReady_iff, ``missing_iff, ``pick_iff, ``Schedule.perm, ``Schedule.ordered, ``Schedule.unique, ``Schedule.of_ordered,
      ``schedule_iff, ``cycle_of_blocked, ``Schedule.chain, ``Schedule.build, ``Schedule.linkFiles_eq,
      ``Schedule.linkAfter, ``Schedule.linkAfter_eq, ``Standard.linkFiles_schedule, ``Standard.linkSources_schedule,
      ``Standard.wordSize_perm, ``Standard.linkFiles_classify, ``Standard.prepare_eq_of_schedule, ``Standard.linkFiles_eq_of_schedule] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Elaboration.Scheduling
