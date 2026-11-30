module

public import Silmaril.Servers.Redis.Data.Sets.Defs
import Silmaril.Proofs.Servers.Redis.Data.Sets.Basic

public section

namespace Silmaril.Servers.Redis.Data.Sets

theorem unorderedReply_eq_some_iff {expected choice : List Bytes} {reply : Reply} :
    unorderedReply expected choice = some reply ↔
      expected.Perm choice ∧ reply = .array (choice.map Reply.bulk) := by
  simp only [unorderedReply, List.isPerm_iff]
  split <;> simp_all [eq_comm]

theorem error_preserves_store {store next : Store} {command : Command} {reason : Error}
    (h : atomic store command (.error reason) next) : next = store :=
  Proofs.Servers.Redis.Data.Sets.error_preserves_store h

end Silmaril.Servers.Redis.Data.Sets
