module

public import Silmaril.Machine.BPF.MapBridge.Traversal
import Silmaril.Machine.BPF.Maps.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.MapBridge
open Silmaril.Machine.BPF Silmaril.Machine.BPF.MapBridge

theorem exposed_byte (w : World) (m : Maps.State) (bs : Maps.Bytes) (i : Nat)
    (hi : i < w.shared.width) :
    (expose w m bs).memory.readByte? (base + i) = bs[i]? ∧
      ((expose w m bs).memory (base + i)).writable = false := by
  cases hb : bs[i]? <;>
    simp [expose, Extended.Memory.replace, hi, hb, Extended.Memory.readByte?,
      Extended.Cell.byte?, Extended.Cell.writable]

theorem lookup_effect (cpu : Nat) (r : Request) (k v : Maps.Bytes)
    (hc : cpu < r.world.shared.cpus) (hs : r.world.shared.spec.isSequence = false)
    (hd : decodeCall r = some (.lookup k))
    (hv : (Maps.ValueRef.mk k (lane r.world.shared cpu)).read r.world.shared = some v) :
    oracle cpu r = .returned address (expose r.world r.world.shared v) := by
  unfold lane at hv
  simp [oracle, hd, Maps.State.helper, Nat.not_le.mpr hc, hs, Maps.State.pointer,
    hv, respond, pure, Except.pure]

theorem update_effect (cpu : Nat) (r : Request) (k v : Maps.Bytes) (f : UInt64) (m : Maps.State)
    (hc : cpu < r.world.shared.cpus) (hd : decodeCall r = some (.update k v f))
    (hu : r.world.shared.updateLane k (lane r.world.shared cpu) v f = .ok m) :
    oracle cpu r = .returned 0 (expose r.world m []) ∧
      (Maps.ValueRef.mk k (lane r.world.shared cpu)).read m = some v := by
  constructor
  · unfold lane at hu
    simp [oracle, hd, Maps.State.helper, Nat.not_le.mpr hc, hu, respond] <;> rfl
  · simpa using Maps.lane_refines _ _ _ _ _ (lane r.world.shared cpu) _ hu

theorem delete_effect (cpu : Nat) (r : Request) (k : Maps.Bytes) (m : Maps.State)
    (hc : cpu < r.world.shared.cpus) (hd : decodeCall r = some (.delete k))
    (hu : r.world.shared.delete k = .ok m) :
    oracle cpu r = .returned 0 (expose r.world m []) ∧
      m.view = (fun q => if q = k then none else r.world.shared.view q) := by
  refine ⟨?_, Maps.delete_refines _ _ _ hu⟩
  simp [oracle, hd, Maps.State.helper, Nat.not_le.mpr hc, hu, respond] <;> rfl

theorem decode_update (r : Request) (ka va flags : Extended.Word) (k v : Maps.Bytes)
    (ht : r.target = .inl 2)
    (hs : r.world.shared.spec.isHash || r.world.shared.spec.isArray)
    (h1 : r.args 0 = some handle) (h2 : r.args 1 = some ka)
    (h3 : r.args 2 = some va) (h4 : r.args 3 = some flags)
    (hk : readBytes r.world.memory ka r.world.shared.spec.keySize.toNat = some k)
    (hv : readBytes r.world.memory va r.world.shared.width = some v) :
    decodeCall r = some (.update k v (UInt64.ofBitVec flags)) := by
  simp [decodeCall, guard, ht, hs, h1, h2, h3, h4, hk, hv]

theorem step_helper (fd : UInt32) (p : List ISA.Extended.Concrete) (cpu t : Nat)
    (s : Extended.State Maps.State) (id : ISA.Imm) (h : Maps.Helper)
    (hf : Extended.fetch p s.pc = some (.helper id))
    (hd : decodeCall (Extended.request (.inl id) s) = some h) :
    Extended.step (config fd) p (driver cpu t) s =
      Extended.resume s (respond s.world (s.world.shared.helper cpu h)) := by
  simp [Extended.step, Extended.dispatch, hf, driver, oracle, hd]
  rfl

end Silmaril.Proofs.Machine.BPF.MapBridge
