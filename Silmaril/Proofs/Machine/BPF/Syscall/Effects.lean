module

public import Silmaril.Machine.BPF.Syscall.Defs
import Silmaril.Machine.BPF.Maps.Thms
import Silmaril.Proofs.Machine.BPF.Syscall.Objects

public section
namespace Silmaril.Proofs.Machine.BPF.Syscall
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Syscall
open Maps (Attr State Elem Bytes Batch)

theorem abi_call (cfg : Platform) (s : Store) (mem : Memory) (a : Attr) (n : Nat)
    (h : a.extent + n ≤ 168) :
    invokeBytes cfg s mem a.cmd (a.encode ++ List.replicate n 0) =
      some (wire (invoke cfg s mem a) n) := by
  rw [invokeBytes, Maps.attr_padded_roundtrip _ _ h]
  simp [guard, ← Maps.attr_length]

theorem update_alias (cfg : Platform) (s : Store) (mem : Memory) (e : Elem)
    (alias : UInt32) (ref other : Fd) (m t : State) (k v : Bytes)
    (hfd : s.resolve e.fd = some (ref, m)) (ha : s.resolve alias = some (other, m))
    (hid : other.id = ref.id) (hw : ref.access ≠ .ro) (hf : m.frozen = false)
    (hk : Maps.copyIn mem.read e.key m.spec.keySize.toNat = .ok k)
    (hv : Maps.copyIn mem.read e.value m.bufferSize = .ok v)
    (hu : m.updateBuffer k v e.flags = .ok t) :
    let r := invoke cfg s mem (.update e)
    r.rc = some 0 ∧ r.store.resolve alias = some (other, t) ∧ r.mem = mem := by
  have hs : m.syscall e.fd mem.read (.update e) = .ok ⟨t, none⟩ := by
    simp [Maps.State.syscall, hf, hk, hv, hu, bind, Except.bind, pure, Except.pure]
  simp [invoke, byFd, hfd, permitted, hw, hf, element, hs,
    resolve_save _ _ _ _ _ _ ha, hid]

theorem lookup_copy (cfg : Platform) (s : Store) (mem out : Memory) (e : Elem)
    (ref : Fd) (m : State) (k v : Bytes)
    (hfd : s.resolve e.fd = some (ref, m)) (hr : ref.access ≠ .wo) (hf : e.flags = 0)
    (hk : Maps.copyIn mem.read e.key m.spec.keySize.toNat = .ok k)
    (hv : m.readBuffer k false = .ok (m, v)) (ho : mem.write e.value v = some out) :
    let r := invoke cfg s mem (.lookup e)
    r.rc = some 0 ∧ r.mem = out ∧ r.store.resolve e.fd = some (ref, m) := by
  have hs : m.syscall e.fd mem.read (.lookup e) = .ok ⟨m, some (e.value, v)⟩ := by
    simp [Maps.State.syscall, Attr.cmd, hf, hk, hv, bind, Except.bind, pure, Except.pure]
  simp [invoke, byFd, hfd, permitted, hr, element, hs, ho, resolve_save _ _ _ _ _ _ hfd]

theorem freeze_alias (cfg : Platform) (s : Store) (mem : Memory) (fd alias : UInt32)
    (ref other : Fd) (m : State) (hfd : s.resolve fd = some (ref, m))
    (ha : s.resolve alias = some (other, m)) (hid : other.id = ref.id)
    (hw : ref.access ≠ .ro) (hf : m.frozen = false) :
    let r := invoke cfg s mem (.freeze fd)
    r.rc = some 0 ∧ r.store.resolve alias = some (other, { m with frozen := true }) := by
  have hs : m.syscall fd mem.read (.freeze fd) = .ok ⟨{ m with frozen := true }, none⟩ := by
    simp [Maps.State.syscall, hf, bind, Except.bind, pure, Except.pure]
  simp [invoke, byFd, hfd, permitted, hw, hf, element, hs,
    resolve_save _ _ _ _ _ _ ha, hid]

private theorem install_prefix (mem : Memory) (addr : Nat) (bs : Bytes) (n : Nat)
    (h : n ≤ bs.length) :
    (List.range n).mapM (fun i => mem.install addr bs (addr + i)) = some (bs.take n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : n < bs.length := by omega
    rw [List.range_succ, List.mapM_append, ih (by omega), List.take_succ_eq_append_getElem hi]
    simp [Memory.install, hi]

theorem write_read (mem out : Memory) (a : UInt64) (v : Bytes)
    (h : mem.write a v = some out) : out.read a v.length = some v := by
  unfold Memory.write at h
  split at h <;> try contradiction
  rename_i hr
  cases h
  by_cases he : a != 0 && a.toNat + v.length ≤ 2^64
  · simp [Memory.read, guard, he, install_prefix]
  · simp [Memory.read, guard, failure, he] at hr

/-- Two FDs need neither identical access bits nor identical numbers. -/
theorem update_lookup (cfg : Platform) (s : Store) (mem out : Memory) (e : Elem)
    (alias : UInt32) (dest : UInt64) (ref other : Fd) (m t : State) (k v : Bytes)
    (hfd : s.resolve e.fd = some (ref, m)) (ha : s.resolve alias = some (other, m))
    (hid : other.id = ref.id) (hw : ref.access ≠ .ro) (hr : other.access ≠ .wo)
    (hf : m.frozen = false) (hs : m.spec.isSequence = false) (hc : m.spec.perCpu = false)
    (hk : Maps.copyIn mem.read e.key m.spec.keySize.toNat = .ok k)
    (hv : Maps.copyIn mem.read e.value m.bufferSize = .ok v)
    (hlen : v.length = m.bufferSize) (hp : m.put k [v] e.flags = .ok t)
    (ho : mem.write dest v = some out) :
    let u := invoke cfg s mem (.update e)
    let l := invoke cfg u.store u.mem (.lookup ⟨alias, e.key, dest, 0⟩)
    u.rc = some 0 ∧ l.rc = some 0 ∧ l.mem.read dest v.length = some v := by
  have hup : m.updateBuffer k v e.flags = .ok t := by
    simp [State.updateBuffer, hs, hc, hlen, hp]
  have hcheck : m.checkPut k [v] e.flags = .ok () ∧ t.spec = m.spec := by
    cases hu : m.checkPut k [v] e.flags <;> rw [State.put, hu] at hp
    · contradiction
    · cases hp
      exact ⟨rfl, rfl⟩
  have view := Maps.put_refines m k [v] e.flags
  rw [hp, hcheck.1] at view
  have hkey : t.view k = some [v] := by simpa using congrFun (Except.ok.inj view) k
  have hread : t.readBuffer k false = .ok (t, v) := by
    simp [State.readBuffer, hcheck.2, hs, hc, hkey]
    rfl
  obtain ⟨rc, fd, memEq⟩ :=
    update_alias cfg s mem e alias ref other m t k v hfd ha hid hw hf hk hv hup
  dsimp only
  rw [memEq]
  obtain ⟨status, output, _⟩ := lookup_copy cfg _ mem out ⟨alias, e.key, dest, 0⟩ other t k v
    fd hr rfl (by simpa [hcheck.2] using hk) hread ho
  exact ⟨rc, status, by rw [output, write_read _ _ _ _ ho]⟩

end Silmaril.Proofs.Machine.BPF.Syscall
