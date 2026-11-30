module

import Silmaril.Machine.SQLite.GlobalState.ObjectGraph.All

/-! Consumer checks through the single public import. -/

open Silmaril.Machine.SQLite
open GlobalState.ObjectGraph

#check Snapshot.node_observations
#check Snapshot.edge_of_field
#check Storage.OpenFiles.resolveRead_spec
#check Storage.ObjectRead.named_cold_warm
#check PublicHandle.projectIds
#check PublicHandle.zombie_no_input
#check PublicHandle.PointerProjection.projectPointers
#check PublicHandle.PointerProjection.toIds
#check PublicHandle.PointerProjection.project_commutes

#check_failure PublicHandle.PointerProjection.Ref.pointer
