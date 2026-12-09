module

public import Silmaril.Machine.BPF.Host.Defs
import Silmaril.Machine.BPF.Programs.Thms
import Silmaril.Machine.BPF.ISA.Thms

public section
namespace Silmaril.Machine.BPF.Host.Proofs
open Programs
variable {α : Type}

theorem run_append {m : Model α} {p : Profile} {s t u : α} {xs ys : List Event}
    (h : Run p m s xs t) (k : Run p m t ys u) : Run p m s (xs ++ ys) u := by
  induction h with
  | nil => exact k
  | cons hp he _ ih => exact .cons hp he (ih k)

theorem advance_sound (a : Adapter α) (code : Code) (s t : VM) (host next : State α)
    (es : List Event) (h : advance? a code s t host = some (es, next)) :
    Run a.profile (concrete a.handle) host es next := by
  simp [advance?, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, replay⟩ := h
  exact (replay_iff ..).mp replay

theorem loop_sound (a : Adapter α) (code : Code) (n : Nat) (s : VM)
    (host : State α) (r : Result α) (h : loop a code n s host = .ok r) :
    Extended.run config code (driver a code s host) n s = .stop (.exit r.word) r.vm ∧
      Invocation a.profile (concrete a.handle) host r.events (UInt64.ofBitVec r.word)
        r.host r.verdict := by
  induction n generalizing s host r with
  | zero => simp [loop] at h
  | succ n ih =>
    simp only [loop] at h
    cases edge : Extended.step config code (oracle a host) s with
    | stop why t =>
      cases why with
      | fault => simp [edge] at h
      | exit word =>
        cases hv : a.profile.hook.exit? (UInt64.ofBitVec word) with
        | none => simp [edge, hv] at h
        | some v =>
          simp only [edge, hv, Except.ok.injEq] at h
          subst r
          exact ⟨by simp only [Extended.run, driver, edge], .nil _, hv⟩
    | next t =>
      cases ha : advance? a code s t host with
      | none => simp [edge, ha] at h
      | some pair =>
        obtain ⟨es, next⟩ := pair
        cases hr : loop a code n t next with
        | error => simp [edge, ha, hr] at h
        | ok out =>
          simp only [edge, ha, hr, Except.ok.injEq] at h
          subst r
          obtain ⟨vm, run, ret⟩ := ih t next out hr
          have tail : (driver a code s host).tail = driver a code t next := by
            funext i
            simp only [Extended.Driver.tail, driver, edge, ha]
          refine ⟨?_, run_append (advance_sound _ _ _ _ _ _ _ ha) run, ret⟩
          simpa only [Extended.run, driver, edge, tail] using vm

theorem run_sound (a : Adapter α) (code : Code) (n : Nat) (host : State α)
    (r : Result α) (h : run a code n host = .ok r) :
    let s := initial a.profile host.ctx
    Extended.run config code (driver a code s host) n s = .stop (.exit r.word) r.vm ∧
      Invocation a.profile (concrete a.handle) host r.events (UInt64.ofBitVec r.word)
        r.host r.verdict := by
  unfold run at h
  split at h
  · contradiction
  split at h
  · contradiction
  exact loop_sound _ _ _ _ _ _ h

theorem runBytes_sound (a : Adapter α) (bs : List ISA.Byte) (n : Nat) (host : State α)
    (r : Result α) (h : runBytes a bs n host = .ok r) :
    let s := initial a.profile host.ctx
    ∃ code, ISA.Extended.fromBytes config.host .linux618 features bs = some code ∧
      Extended.runBytes config .linux618 features bs (driver a code s host) n s =
        .stop (.exit r.word) r.vm ∧
      Invocation a.profile (concrete a.handle) host r.events (UInt64.ofBitVec r.word)
        r.host r.verdict := by
  unfold runBytes at h
  cases dec : ISA.Extended.fromBytes config.host .linux618 features bs with
  | none => simp [dec] at h
  | some code =>
    simp only [dec] at h
    obtain ⟨vm, invocation⟩ := run_sound _ _ _ _ _ h
    exact ⟨code, rfl, by simpa only [Extended.runBytes, dec] using vm, invocation⟩

theorem runBytes_projects (a : Adapter α) (bs : List ISA.Byte) (n : Nat) (host : State α)
    (r : Result α) (h : runBytes a bs n host = .ok r) :
    Invocation a.profile contextOnly host.ctx r.events (UInt64.ofBitVec r.word)
      r.host.ctx r.verdict ∧
    Invocation a.profile permissionsOnly () r.events (UInt64.ofBitVec r.word) () r.verdict := by
  obtain ⟨_, _, _, inv⟩ := runBytes_sound _ _ _ _ _ h
  have replay := (invoke_iff ..).mpr inv
  exact ⟨invoke_context _ _ replay, invoke_permissions _ _ inv⟩

theorem runBytes_simulates {β : Type} (a : Adapter α) (m : Model β) (rel : State α → β → Prop)
    (sim : Simulates (concrete a.handle) m rel) (bs : List ISA.Byte) (n : Nat)
    (host : State α) (r : Result α) (h : runBytes a bs n host = .ok r)
    (before : β) (start : rel host before) :
    ∃ after, Invocation a.profile m before r.events (UInt64.ofBitVec r.word) after r.verdict ∧
      rel r.host after := by
  obtain ⟨_, _, _, inv⟩ := runBytes_sound _ _ _ _ _ h
  obtain ⟨endState, hist, related⟩ := simulate _ _ _ _ sim inv.1 before start
  exact ⟨endState, ⟨hist, inv.2⟩, related⟩

theorem runBytes_encode (a : Adapter α) (code : Code) (n : Nat) (host : State α)
    (ok : code.all (ISA.Extended.wellFormed .linux618 features)) :
    runBytes a (ISA.Extended.toBytes config.host code) n host = run a code n host := by
  have dec := (ISA.Extended.fromBytes_iff config.host .linux618 features
    (ISA.Extended.toBytes config.host code) code).mpr ⟨ok, rfl⟩
  simp only [runBytes, dec]

theorem runBytes_xdp_frame (bs : List ISA.Byte) (n : Nat) (host : State (Option UInt32))
    (r : Result (Option UInt32)) (h : runBytes xdp bs n host = .ok r) :
    r.host.ctx = host.ctx := by
  obtain ⟨_, _, _, inv⟩ := runBytes_sound _ _ _ _ _ h
  exact xdp_frame ((replay_iff ..).mpr inv.1)

theorem runBytes_socket_length (bs : List ISA.Byte) (n : Nat) (host : State UInt32)
    (r : Result UInt32) (h : runBytes socketFilter bs n host = .ok r) :
    r.host.ctx 0 = host.ctx 0 := by
  obtain ⟨_, _, _, inv⟩ := runBytes_sound _ _ _ _ _ h
  exact socket_length_preserved ((replay_iff ..).mpr inv.1)

theorem install_frame (p : Profile) (m : Store) (w : Extended.World Unit) (i : Nat)
    (outside : i < contextBase ∨ contextBase + contextSize ≤ i) :
    (install p m w).memory i = w.memory i := by
  unfold install Extended.Memory.replace
  simp only
  split <;> first | omega | rfl

theorem callee_kfunc (objects : Nat → Option Nat) (k : ISA.Extended.KfuncId) (c : Callee) :
    callee? objects (.inr k) = some c ↔
      0 ≤ k.moduleIndex.toInt ∧ k.btfId ≠ 0 ∧
        ∃ obj, objects k.moduleIndex.toNat = some obj ∧ Callee.kfunc obj (UInt32.ofBitVec k.btfId) = c := by
  simp [callee?, guard, Option.bind_eq_some_iff, and_assoc]

theorem resolve_allowed (a : Adapter α) (req : Request) (c : Callee) (args : List Value)
    (h : resolve? a req = some (c, args)) :
    callee? a.objectAt req.target = some c ∧ a.profile.allows c = true ∧
      ∃ sig, a.signature c = some sig ∧ arguments? sig req = some args := by
  simp [resolve?, Option.bind_eq_some_iff, guard] at h
  obtain ⟨_, ht, hp, sig, hs, ha, rfl⟩ := h
  exact ⟨ht, hp, sig, hs, ha⟩

theorem call_binds (a : Adapter α) (target : Target) (s t : VM) (es : List Event)
    (h : callEvents? a target s t = some es) :
    ∃ c args w, resolve? a (Extended.request target s) = some (c, args) ∧
      t.regs 0 = some w ∧ es = [.call c args (.scalar (UInt64.ofBitVec w))] := by
  simp [callEvents?, Option.bind_eq_some_iff] at h
  obtain ⟨c, args, hr, w, hw, he⟩ := h
  exact ⟨c, args, w, hr, hw, he.symm⟩

private theorem of_toOption {ε : Type} {z : Except ε α} {a : α}
    (h : z.toOption = some a) : z = .ok a := by
  cases z <;> simp_all [Except.toOption]

theorem read_binds (p : Profile) (m : Store) (s t : VM) (size : ISA.Size)
    (base dst : ISA.Reg) (off : ISA.Off) (i w : Nat) (v : Value)
    (h : memoryEvents? p m s t size base off (some dst) false = some [.read i w v]) :
    ∃ addr x, Extended.address s.regs base off = .ok addr ∧ addr.toNat = contextBase + i ∧
      w = Extended.bytes size ∧ m i = some v ∧ encodeValue v = some x ∧ t.regs dst = some x := by
  simp [memoryEvents?, Option.bind_eq_some_iff, guard] at h
  obtain ⟨addr, ha, h⟩ := h
  split at h
  · simp at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨⟨lower, _⟩, _, _, hm, x, hv, hx, rfl, rfl, rfl⟩ := h
  exact ⟨addr, x, of_toOption ha, by omega, rfl, hm, hv, hx⟩

theorem write_binds (p : Profile) (m : Store) (s t : VM) (size : ISA.Size)
    (base : ISA.Reg) (off : ISA.Off) (i w : Nat) (v : Value)
    (h : memoryEvents? p m s t size base off none false = some [.write i w v]) :
    ∃ addr x, Extended.address s.regs base off = .ok addr ∧ addr.toNat = contextBase + i ∧
      w = Extended.bytes size ∧ t.world.memory.load config.host config.aligned size addr = .ok x ∧
      v = .scalar (UInt64.ofBitVec x) := by
  simp [memoryEvents?, Option.bind_eq_some_iff, guard] at h
  obtain ⟨addr, ha, h⟩ := h
  split at h
  · simp at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨⟨lower, _⟩, _, x, hx, rfl, rfl, rfl⟩ := h
  exact ⟨addr, x, of_toOption ha, by omega, rfl, of_toOption hx, rfl⟩

theorem reply_binds (a : Adapter α) (host : State α) (req : Request) (r : Extended.Reply Unit)
    (h : reply? a host req = some r) :
    ∃ c args value next, resolve? a req = some (c, args) ∧
      a.handle c args host = some (.scalar value, next) ∧
      storeOK (layout a.profile) next.ctx = true ∧
      r = .returned value.toBitVec (install a.profile next.ctx req.world) := by
  simp [reply?, Option.bind_eq_some_iff, guard] at h
  obtain ⟨c, args, hr, v, next, hv, hs⟩ := h
  cases v with
  | ref => simp at hs
  | scalar value =>
    simp [Option.bind_eq_some_iff] at hs
    exact ⟨c, args, value, next, hr, hv, hs.1, hs.2.symm⟩

end Silmaril.Machine.BPF.Host.Proofs
