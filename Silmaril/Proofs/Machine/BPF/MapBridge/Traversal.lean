module

public import Silmaril.Machine.BPF.MapBridge.Traversal
import Silmaril.Proofs.Machine.BPF.MapBridge.Effects
import Silmaril.Machine.BPF.Loops.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.MapBridge
open Silmaril.Machine.BPF Silmaril.Machine.BPF.MapBridge

private theorem gather (m : Maps.State) (cpu : Nat) (ks : List Maps.Bytes) (xs : List Entry)
    (h : ks.mapM (entry m cpu) = some xs) :
    xs.map Prod.fst = ks ∧ ∀ kv ∈ xs, (Maps.ValueRef.mk kv.1 (lane m cpu)).read m = some kv.2 := by
  induction ks generalizing xs with
  | nil => simp_all
  | cons k ks ih =>
    simp [List.mapM_cons, Option.bind_eq_some_iff, entry] at h
    grind

theorem snapshot_exact (m : Maps.State) (cpu : Nat) (xs : List Entry)
    (h : snapshot m cpu = some xs) :
    xs.map Prod.fst = keys m ∧
      ∀ kv ∈ xs, (Maps.ValueRef.mk kv.1 (lane m cpu)).read m = some kv.2 := by
  simp [snapshot, Option.bind_eq_some_iff] at h
  exact gather _ _ _ _ h.2

theorem visits_bound {σ : Type} (m : Maps.State) (cpu : Nat) (f : Callback σ)
    (s : σ) (r : Loops.Reply σ) (h : forEachMap m cpu 0 f s = some r) :
    0 ≤ r.rc ∧ r.rc ≤ (if m.spec.isArray then m.capacity else m.table.length : Nat) := by
  simp [forEachMap, Option.bind_eq_some_iff] at h
  obtain ⟨xs, hx, rfl⟩ := h
  have hn := congrArg List.length (snapshot_exact _ _ _ hx).1
  have bound := Loops.mapElem_bound m xs f s
  cases ha : m.spec.isArray <;> simp_all [keys]

theorem snapshot_lookup (r : Request) (cpu : Nat) (xs : List Entry) (k v : Maps.Bytes)
    (hs : snapshot r.world.shared cpu = some xs) (hm : (k, v) ∈ xs)
    (hd : decodeCall r = some (.lookup k)) :
    oracle cpu r = .returned address (expose r.world r.world.shared v) := by
  have hv := (snapshot_exact _ _ _ hs).2 (k,v) hm
  simp [snapshot, guard, Option.bind_eq_some_iff] at hs
  have hn : r.world.shared.spec.isSequence = false := by
    simp_all [Maps.Spec.isHash, Maps.Spec.isArray, Maps.Spec.isSequence]
    grind
  exact lookup_effect _ _ _ _ hs.1.2 hn hd hv

end Silmaril.Proofs.Machine.BPF.MapBridge
