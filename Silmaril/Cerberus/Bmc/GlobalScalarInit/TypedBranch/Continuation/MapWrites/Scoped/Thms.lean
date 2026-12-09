module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.MapWrites.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.ScopedMapWrites

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites

open CoreAdapter
open Preexec.ActionMap.Writes (roles)

/-- Global writes and promotions precede the parameter-free reader's
writes. Distinct reader IDs, disjoint from the two global emissions,
produce the final role bindings used at `mk_preexec`. -/
theorem scoped_bindings (emit : Path → Option Nat) (initialTid tid : Int) (a b : Nat)
    (ha : emit (Stage.path .create) = some a) (hb : emit (Stage.path .store) = some b) (ab : a ≠ b)
    (s : Scope) (n : Nat) (p : Path) (body : Body) (e : Eval) (t : Order.Tree) (cache : ActionCache.Table)
    (he : eval s n p body = some e) (ht : Order.resolve s n p body = some t)
    (hc : ActionCache.derive s n p body = some cache) (nd : t.plan.ids.Nodup)
    (da : a ∉ e.actions.map Prod.fst) (db : b ∉ e.actions.map Prod.fst) :
    ∃ seed m, GlobalScalarInit.MapWrites.initializer emit initialTid tid = some seed ∧
      replay tid cache.cache seed t = some m ∧ roles m a = some ⟨a,initialTid⟩ ∧
      roles m b = some ⟨b,tid⟩ ∧ ∀ id ∈ e.actions.map Prod.fst, roles m id = some ⟨id,tid⟩ :=
  scopedBindingsProof emit initialTid tid a b ha hb ab s n p body e t cache he ht hc nd da db

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites
