module

public import Silmaril.Process.Mt.Drf.Sync.Defs
public import Silmaril.Process.Mt.Prim.Defs
import Silmaril.Proofs.Process.Mt.Drf.Sync

/-!
# DRF-SC corrected statements: results

PROVED (standard axioms; proofs in `Silmaril/Proofs/Process/Mt/Drf/Sync.lean`):

* `table_primGhost`: every standard primitive (`Prim.table`) keeps the library ghost, the
  premise `PrimGhost` that `Task.drfScPrim` adds to `Task.drfScSync`.

The refutations of `Task.drfSc`, `Task.drfScSync` and `Task.drfScPrim` are in
`Drf/Sync/Counter/Thms`.
-/

@[expose] public section

namespace Silmaril.Process.Mt

theorem table_primGhost {γ : Type} : PrimGhost (Prim.table : PrimTable γ) :=
  Silmaril.Proofs.Process.Mt.Sync.table_primGhost

end Silmaril.Process.Mt
