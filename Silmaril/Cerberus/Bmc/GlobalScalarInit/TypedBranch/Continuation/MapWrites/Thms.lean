module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Alignment.Thms
public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Writes.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.ReaderMapWrites

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites

open CoreAdapter
open Preexec.ActionMap.Writes (roles)

/-- The taint pass runs after reader leaf writes but before order
promotion, and can resolve all reader IDs in that snapshot. -/
theorem first_binding (tid : Int) (base : Preexec.ActionMap.Writes.Map) (t : Order.Tree)
    (nd : t.plan.ids.Nodup) (i : Nat) (hi : i ∈ t.plan.ids) :
    roles (Preexec.ActionMap.Writes.install base (first tid t)) i = some ⟨i,tid⟩ :=
  firstBindingProof tid base t nd i hi

/-- Resolve the reader's leaf writes and postorder map updates from the same
accepted expanded source. The cache is independently derived. The reader
bindings cover all emitted IDs, including inactive occurrences, and roles
from the earlier global phase survive outside the reader footprint. -/
theorem reader_bindings (s : Scope) (n : Nat) (p : Path) (body : Body) (e : Eval) (t : Order.Tree)
    (cache : ActionCache.Table) (tid : Int) (base : Preexec.ActionMap.Writes.Map)
    (he : eval s n p body = some e) (ht : Order.resolve s n p body = some t)
    (hc : ActionCache.derive s n p body = some cache) (nd : t.plan.ids.Nodup) :
    ∃ m, replay tid cache.cache base t = some m ∧
      (∀ id ∈ e.actions.map Prod.fst, roles m id = some ⟨id,tid⟩) ∧
      ∀ id ∉ e.actions.map Prod.fst, roles m id = roles base id :=
  readerBindingsProof s n p body e t cache tid base he ht hc nd

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites
