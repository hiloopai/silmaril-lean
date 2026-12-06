module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.MapWrites.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites

open CoreAdapter
open Preexec.ActionMap.Writes (roles)

theorem scopedBindingsProof (emit : Path → Option Nat) (initialTid tid : Int) (a b : Nat)
    (ha : emit (Stage.path .create) = some a) (hb : emit (Stage.path .store) = some b) (ab : a ≠ b)
    (s : Scope) (n : Nat) (p : Path) (body : Body) (e : Eval) (t : Order.Tree) (cache : ActionCache.Table)
    (he : eval s n p body = some e) (ht : Order.resolve s n p body = some t)
    (hc : ActionCache.derive s n p body = some cache) (nd : t.plan.ids.Nodup)
    (da : a ∉ e.actions.map Prod.fst) (db : b ∉ e.actions.map Prod.fst) :
    ∃ seed m, GlobalScalarInit.MapWrites.initializer emit initialTid tid = some seed ∧
      replay tid cache.cache seed t = some m ∧ roles m a = some ⟨a,initialTid⟩ ∧
      roles m b = some ⟨b,tid⟩ ∧ ∀ id ∈ e.actions.map Prod.fst, roles m id = some ⟨id,tid⟩ := by
  obtain ⟨seed,hs,hsa,hsb⟩ := GlobalScalarInit.MapWrites.initializer_roles emit initialTid tid a b ha hb ab
  obtain ⟨m,hm,reader,keep⟩ := reader_bindings s n p body e t cache tid seed he ht hc nd
  exact ⟨seed,m,hs,hm,(keep a da).trans hsa,(keep b db).trans hsb,reader⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites
