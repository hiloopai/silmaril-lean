module

public import Silmaril.Machine.BPF.MapBridge.Defs
import Silmaril.Proofs.Machine.BPF.MapBridge.Declarations
import Silmaril.Proofs.Machine.BPF.MapBridge.Effects
import Silmaril.Proofs.Machine.BPF.MapBridge.Traversal

public section
namespace Silmaril.Machine.BPF.MapBridge

theorem sections_valid (bs data : Maps.Bytes) (syms : Symbols) (maps : List Binding)
    (h : fromSections bs data syms = some maps) :
    ∃ g, BTF.parse ⟨8, true⟩ bs = some (.le, g) ∧
      (mapsSection g).isSome ∧ fromGraph g data syms = some maps :=
  Silmaril.Proofs.Machine.BPF.MapBridge.sections_valid bs data syms maps h

theorem typed_pointee (g : BTF.Graph) (id t size : Nat)
    (hp : g.kindAt id = some (.ptr t)) (hs : g.sizeOf 8 t = some size)
    (ht : t < 2^32) (hb : size < 2^32) :
    typedShape g id = some (Maps.Btf.typed t.toUInt32 size.toUInt32) :=
  Silmaril.Proofs.Machine.BPF.MapBridge.typed_pointee g id t size hp hs ht hb

theorem section_roundtrip (g : BTF.Graph) (h : g.wireFits) (data : Maps.Bytes) (syms : Symbols) :
    (BTF.encode .le g).bind (fun bs => fromSections bs data syms) = fromGraph g data syms :=
  Silmaril.Proofs.Machine.BPF.MapBridge.section_roundtrip g h data syms

theorem declarations_sound (g : BTF.Graph) (data : Maps.Bytes) (syms : Symbols)
    (bs : List Binding) (b : Binding) (h : fromGraph g data syms = some bs) (hb : b ∈ bs) :
    ∃ t, g.kindAt b.varId = some (.var t 1) ∧ g.sizeOf 8 t = some b.size ∧
      parseStruct g t = some b.decl :=
  Silmaril.Proofs.Machine.BPF.MapBridge.declarations_sound g data syms bs b h hb

theorem typed_initial (g : BTF.Graph) (id : Nat) (s : Maps.Spec) (k v fd : UInt32)
    (cpus : Nat) (ht : s.kind ≠ .unspec) (hk : k ≠ 0) (hv : v ≠ 0)
    (hm : members g id = some (Maps.Btf.typedMembers s k v)) :
    (parseStruct g id).map (fun d => (d.outer.create fd 0).initial cpus) =
      (Maps.Legacy.decode s.fields.encode).map (fun d => ({ fields := d } : Maps.Create).initial cpus) :=
  Silmaril.Proofs.Machine.BPF.MapBridge.typed_initial g id s k v fd cpus ht hk hv hm

theorem exposed_byte (w : World) (m : Maps.State) (bs : Maps.Bytes) (i : Nat)
    (hi : i < w.shared.width) :
    (expose w m bs).memory.readByte? (base + i) = bs[i]? ∧
      ((expose w m bs).memory (base + i)).writable = false :=
  Silmaril.Proofs.Machine.BPF.MapBridge.exposed_byte w m bs i hi

theorem decode_update (r : Request) (ka va flags : Extended.Word) (k v : Maps.Bytes)
    (ht : r.target = .inl 2)
    (hs : r.world.shared.spec.isHash || r.world.shared.spec.isArray)
    (h1 : r.args 0 = some handle) (h2 : r.args 1 = some ka)
    (h3 : r.args 2 = some va) (h4 : r.args 3 = some flags)
    (hk : readBytes r.world.memory ka r.world.shared.spec.keySize.toNat = some k)
    (hv : readBytes r.world.memory va r.world.shared.width = some v) :
    decodeCall r = some (.update k v (UInt64.ofBitVec flags)) :=
  Silmaril.Proofs.Machine.BPF.MapBridge.decode_update r ka va flags k v ht hs h1 h2 h3 h4 hk hv

theorem lookup_effect (cpu : Nat) (r : Request) (k v : Maps.Bytes)
    (hc : cpu < r.world.shared.cpus) (hs : r.world.shared.spec.isSequence = false)
    (hd : decodeCall r = some (.lookup k))
    (hv : (Maps.ValueRef.mk k (lane r.world.shared cpu)).read r.world.shared = some v) :
    oracle cpu r = .returned address (expose r.world r.world.shared v) :=
  Silmaril.Proofs.Machine.BPF.MapBridge.lookup_effect cpu r k v hc hs hd hv

theorem update_effect (cpu : Nat) (r : Request) (k v : Maps.Bytes) (f : UInt64) (m : Maps.State)
    (hc : cpu < r.world.shared.cpus) (hd : decodeCall r = some (.update k v f))
    (hu : r.world.shared.updateLane k (lane r.world.shared cpu) v f = .ok m) :
    oracle cpu r = .returned 0 (expose r.world m []) ∧
      (Maps.ValueRef.mk k (lane r.world.shared cpu)).read m = some v :=
  Silmaril.Proofs.Machine.BPF.MapBridge.update_effect cpu r k v f m hc hd hu

theorem delete_effect (cpu : Nat) (r : Request) (k : Maps.Bytes) (m : Maps.State)
    (hc : cpu < r.world.shared.cpus) (hd : decodeCall r = some (.delete k))
    (hu : r.world.shared.delete k = .ok m) :
    oracle cpu r = .returned 0 (expose r.world m []) ∧
      m.view = (fun q => if q = k then none else r.world.shared.view q) :=
  Silmaril.Proofs.Machine.BPF.MapBridge.delete_effect cpu r k m hc hd hu

theorem step_helper (fd : UInt32) (p : List ISA.Extended.Concrete) (cpu t : Nat)
    (s : Extended.State Maps.State) (id : ISA.Imm) (h : Maps.Helper)
    (hf : Extended.fetch p s.pc = some (.helper id))
    (hd : decodeCall (Extended.request (.inl id) s) = some h) :
    Extended.step (config fd) p (driver cpu t) s =
      Extended.resume s (respond s.world (s.world.shared.helper cpu h)) :=
  Silmaril.Proofs.Machine.BPF.MapBridge.step_helper fd p cpu t s id h hf hd

theorem snapshot_exact (m : Maps.State) (cpu : Nat) (xs : List Entry)
    (h : snapshot m cpu = some xs) :
    xs.map Prod.fst = keys m ∧
      ∀ kv ∈ xs, (Maps.ValueRef.mk kv.1 (lane m cpu)).read m = some kv.2 :=
  Silmaril.Proofs.Machine.BPF.MapBridge.snapshot_exact m cpu xs h

theorem snapshot_lookup (r : Request) (cpu : Nat) (xs : List Entry) (k v : Maps.Bytes)
    (hs : snapshot r.world.shared cpu = some xs) (hm : (k, v) ∈ xs)
    (hd : decodeCall r = some (.lookup k)) :
    oracle cpu r = .returned address (expose r.world r.world.shared v) :=
  Silmaril.Proofs.Machine.BPF.MapBridge.snapshot_lookup r cpu xs k v hs hm hd

theorem visits_bound {σ : Type} (m : Maps.State) (cpu : Nat) (f : Callback σ)
    (s : σ) (r : Loops.Reply σ) (h : forEachMap m cpu 0 f s = some r) :
    0 ≤ r.rc ∧ r.rc ≤ (if m.spec.isArray then m.capacity else m.table.length : Nat) :=
  Silmaril.Proofs.Machine.BPF.MapBridge.visits_bound m cpu f s r h

theorem exposed_frame (w : World) (m : Maps.State) (bs : Maps.Bytes) (a : Nat)
    (outside : ¬ (base ≤ a ∧ a < base + w.shared.width)) :
    (expose w m bs).memory a = w.memory a := by
  simp [expose, Extended.Memory.replace, outside]

theorem callback_effect (callbacks : Callbacks) (cpu t : Nat) (r : Request)
    (res : Loops.Reply Extended.Memory) (ht : r.target = .inl 164)
    (h : traversal callbacks cpu r = some res) :
    withCallbacks callbacks cpu t r =
      .returned (.ofInt 64 res.rc) (expose { r.world with memory := res.state } r.world.shared []) := by
  simp [withCallbacks, ht, h]

end Silmaril.Machine.BPF.MapBridge
