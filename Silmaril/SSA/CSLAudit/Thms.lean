module

public import Silmaril.SSA.Krishnaswami.Thms
public import Silmaril.SSA.CSLAudit.Rules
public import Silmaril.SSA.CSLAudit.Process.Thms
public import Silmaril.SSA.CSLAudit.Heap.Thms
public import Silmaril.SSA.SeparationInstitution.Examples.Thms
public import Silmaril.SSA.SeparationInstitution.Native.Threads
public import Silmaril.SSA.SeparationInstitution.Native.Refined
public import Silmaril.SSA.SeparationInstitution.Concurrent.Equations
public import Silmaril.SSA.SeparationInstitution.Concurrent.Languages
public import Silmaril.SSA.SeparationInstitution.Dynamic.Thms
public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Views
public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Spin.Examples
public import Silmaril.SSA.ClosedPoolSafety.Examples.Thms
public import Silmaril.SSA.ClosedPoolSafety.ThreadSafety.Thms
public import Silmaril.SSA.ConcurrentSyntax.Thms
public import Silmaril.SSA.ContextHoles.Thms
public import Silmaril.SSA.DeterministicRule.Thms
public import Silmaril.SSA.PoolBisim.Thms
public import Silmaril.SSA.PoolBisimCounter.Thms
public import Silmaril.SSA.PoolTraces.Thms
public import Silmaril.SSA.ThreadLaws.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thms

/-!
# Concurrent separation logic for Neel Krishnaswami’s SSA

This import includes the entire pinned direct API. For a smaller import,
use `CSLAudit.Rules` for λ_lab, `CSLAudit.Heap.Thms` for progress, or
`CSLAudit.Process.Thms` for abstract interleaving. The alternative
revised judgment families must be imported separately. See
`docs/projects/compilers/ssa-csl-audit.md` for attribution and scope.
-/
