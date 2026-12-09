module

public import Silmaril.Machine.BPF.Host.Defs
import Silmaril.Proofs.Machine.BPF.Host.Refinement

/-! Successful executions refine both the Extended machine and Programs host models. -/

public section
namespace Silmaril.Machine.BPF.Host
open Programs
variable {α : Type}

theorem initial_context (p : Profile) (m : Store) : (initial p m).regs 1 = some contextPointer := rfl

theorem callee_helper (objects : Nat → Option Nat) (id : ISA.Imm) :
    callee? objects (.inl id) = some (.helper id.toNat) := rfl

theorem run_sound (a : Adapter α) (code : Code) (n : Nat) (host : State α)
    (r : Result α) (h : run a code n host = .ok r) :
    let s := initial a.profile host.ctx
    Extended.run config code (driver a code s host) n s = .stop (.exit r.word) r.vm ∧
      Invocation a.profile (concrete a.handle) host r.events (UInt64.ofBitVec r.word)
        r.host r.verdict :=
  Proofs.run_sound a code n host r h

theorem runBytes_sound (a : Adapter α) (bs : List ISA.Byte) (n : Nat) (host : State α)
    (r : Result α) (h : runBytes a bs n host = .ok r) :
    let s := initial a.profile host.ctx
    ∃ code, ISA.Extended.fromBytes config.host .linux618 features bs = some code ∧
      Extended.runBytes config .linux618 features bs (driver a code s host) n s =
        .stop (.exit r.word) r.vm ∧
      Invocation a.profile (concrete a.handle) host r.events (UInt64.ofBitVec r.word)
        r.host r.verdict :=
  Proofs.runBytes_sound a bs n host r h

theorem runBytes_projects (a : Adapter α) (bs : List ISA.Byte) (n : Nat) (host : State α)
    (r : Result α) (h : runBytes a bs n host = .ok r) :
    Invocation a.profile contextOnly host.ctx r.events (UInt64.ofBitVec r.word)
      r.host.ctx r.verdict ∧
    Invocation a.profile permissionsOnly () r.events (UInt64.ofBitVec r.word) () r.verdict :=
  Proofs.runBytes_projects a bs n host r h

theorem runBytes_simulates {β : Type} (a : Adapter α) (m : Model β) (rel : State α → β → Prop)
    (sim : Simulates (concrete a.handle) m rel) (bs : List ISA.Byte) (n : Nat)
    (host : State α) (r : Result α) (h : runBytes a bs n host = .ok r)
    (before : β) (start : rel host before) :
    ∃ after, Invocation a.profile m before r.events (UInt64.ofBitVec r.word) after r.verdict ∧
      rel r.host after :=
  Proofs.runBytes_simulates a m rel sim bs n host r h before start

theorem runBytes_encode (a : Adapter α) (code : Code) (n : Nat) (host : State α)
    (ok : code.all (ISA.Extended.wellFormed .linux618 features)) :
    runBytes a (ISA.Extended.toBytes config.host code) n host = run a code n host :=
  Proofs.runBytes_encode a code n host ok

theorem runBytes_xdp_frame (bs : List ISA.Byte) (n : Nat) (host : State (Option UInt32))
    (r : Result (Option UInt32)) (h : runBytes xdp bs n host = .ok r) :
    r.host.ctx = host.ctx :=
  Proofs.runBytes_xdp_frame bs n host r h

theorem runBytes_socket_length (bs : List ISA.Byte) (n : Nat) (host : State UInt32)
    (r : Result UInt32) (h : runBytes socketFilter bs n host = .ok r) :
    r.host.ctx 0 = host.ctx 0 :=
  Proofs.runBytes_socket_length bs n host r h

theorem install_frame (p : Profile) (m : Store) (w : Extended.World Unit) (i : Nat)
    (outside : i < contextBase ∨ contextBase + contextSize ≤ i) :
    (install p m w).memory i = w.memory i :=
  Proofs.install_frame p m w i outside

theorem callee_kfunc (objects : Nat → Option Nat) (k : ISA.Extended.KfuncId) (c : Callee) :
    callee? objects (.inr k) = some c ↔
      0 ≤ k.moduleIndex.toInt ∧ k.btfId ≠ 0 ∧
        ∃ obj, objects k.moduleIndex.toNat = some obj ∧ Callee.kfunc obj (UInt32.ofBitVec k.btfId) = c :=
  Proofs.callee_kfunc objects k c

theorem resolve_allowed (a : Adapter α) (req : Request) (c : Callee) (args : List Value)
    (h : resolve? a req = some (c, args)) :
    callee? a.objectAt req.target = some c ∧ a.profile.allows c = true ∧
      ∃ sig, a.signature c = some sig ∧ arguments? sig req = some args :=
  Proofs.resolve_allowed a req c args h

theorem call_binds (a : Adapter α) (target : Target) (s t : VM) (es : List Event)
    (h : callEvents? a target s t = some es) :
    ∃ c args w, resolve? a (Extended.request target s) = some (c, args) ∧
      t.regs 0 = some w ∧ es = [.call c args (.scalar (UInt64.ofBitVec w))] :=
  Proofs.call_binds a target s t es h

theorem read_binds (p : Profile) (m : Store) (s t : VM) (size : ISA.Size)
    (base dst : ISA.Reg) (off : ISA.Off) (i w : Nat) (v : Value)
    (h : memoryEvents? p m s t size base off (some dst) false = some [.read i w v]) :
    ∃ addr x, Extended.address s.regs base off = .ok addr ∧ addr.toNat = contextBase + i ∧
      w = Extended.bytes size ∧ m i = some v ∧ encodeValue v = some x ∧ t.regs dst = some x :=
  Proofs.read_binds p m s t size base dst off i w v h

theorem write_binds (p : Profile) (m : Store) (s t : VM) (size : ISA.Size)
    (base : ISA.Reg) (off : ISA.Off) (i w : Nat) (v : Value)
    (h : memoryEvents? p m s t size base off none false = some [.write i w v]) :
    ∃ addr x, Extended.address s.regs base off = .ok addr ∧ addr.toNat = contextBase + i ∧
      w = Extended.bytes size ∧ t.world.memory.load config.host config.aligned size addr = .ok x ∧
      v = .scalar (UInt64.ofBitVec x) :=
  Proofs.write_binds p m s t size base off i w v h

theorem reply_binds (a : Adapter α) (host : State α) (req : Request) (r : Extended.Reply Unit)
    (h : reply? a host req = some r) :
    ∃ c args value next, resolve? a req = some (c, args) ∧
      a.handle c args host = some (.scalar value, next) ∧
      storeOK (layout a.profile) next.ctx = true ∧
      r = .returned value.toBitVec (install a.profile next.ctx req.world) :=
  Proofs.reply_binds a host req r h

end Silmaril.Machine.BPF.Host
