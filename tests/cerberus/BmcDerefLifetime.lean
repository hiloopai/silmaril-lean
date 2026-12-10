module

import Silmaril.Cerberus.Bmc.InitializedLifetime.Deref.Thms
meta import Silmaril.Cerberus.Bmc.InitializedLifetime.Deref.Defs

namespace CerberusDerefLifetime

open Silmaril.Cerberus.Bmc InitializedLifetime.Deref InitializedPointers

-- Projection of the pinned escaped-local debug-7 example. The recognized
-- check is Memop 7, not the final Load 8 that uses an undefined pointer.
private def dangling : ObjectFields := ⟨2, ⟨5856⟩⟩
private def kills : List KillRow :=
  [⟨5, true, false, dangling⟩,
   ⟨9, true, true, ⟨1, ⟨5848⟩⟩⟩,
   ⟨10, false, false, ⟨1, ⟨5848⟩⟩⟩]

#guard binding 7 true dangling kills false
#guard !(binding 7 true dangling kills true)
-- Whole-pointer equality is not needed, and replacing the forward edge by
-- a true one removes the only witness to invalidity.
#guard !(result 7 true ⟨2, ⟨5860⟩⟩ kills)
#guard result 7 true dangling (kills.map fun k => { k with beforeKill := true })

end CerberusDerefLifetime
