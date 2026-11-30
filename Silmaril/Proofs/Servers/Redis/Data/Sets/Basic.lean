module

public import Silmaril.Servers.Redis.Data.Sets.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Sets

open Silmaril.Servers.Redis.Data (Store Error)
open Silmaril.Servers.Redis.Data.Sets (Command atomic stepWith)

theorem error_preserves_store {store next : Store} {command : Command} {reason : Error}
    (h : atomic store command (.error reason) next) : next = store := by
  obtain ⟨choice, h⟩ := h
  unfold stepWith at h
  split at h
  · rename_i result _
    cases result <;> simp at h
  · simp_all

end Silmaril.Proofs.Servers.Redis.Data.Sets
