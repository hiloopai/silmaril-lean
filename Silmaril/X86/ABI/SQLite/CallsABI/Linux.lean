module

public import Silmaril.X86.ABI.SQLite.CallsABI.Defs

/-! Native Linux x86-64 register packets for ordinary, returning syscalls. -/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI.X64

open Silmaril.X86 (Word State Reg sysv64)
open Silmaril.X86.ABI

def wireTy? : Linux.Wire → Option Ty
  | .u16 => some .i16
  | .u32 | .s32 => some .i32
  | .ulong | .slong => some .i64
  | .pointer => some .ptr
  | .pointer32 | .unused => none

/-- Reject compat ABIs, unimplemented or control-transferring calls, and
prototypes with unsupported slots. Keep the full result, including errno. -/
def linuxDecl? (s : Linux.Signature) : Option Decl := do
  guard (s.mode = .native ∧ s.availability = .vector ∧ s.flow = .ordinary)
  let params ← s.prototype.fields.mapM (fun f => wireTy? f.wire)
  return ⟨.syscall s.number, .linux64, ⟨params, some .i64⟩⟩

def packWords : (ts : List Ty) → Vals ts → Nat → Word
  | [], _, _ => 0
  | _ :: _, (x, _), 0 => x.setWidth 64
  | _ :: ts, (_, xs), i + 1 => packWords ts xs i

def readWords : (ts : List Ty) → (Nat → Word) → Vals ts
  | [], _ => ()
  | t :: ts, words => ((words 0).setWidth t.width, readWords ts (fun i => words (i + 1)))

/-- All admitted signatures fit in six slots. Extra packet bits are arbitrary. -/
def packetArgs (ts : List Ty) (raw : Linux.RawEntry) : Vals ts :=
  readWords ts fun i => if h : i < 6 then raw.slots ⟨i, h⟩ else 0

def packet (s : Linux.Signature) (ts : List Ty) (a : Vals ts) : Linux.RawEntry :=
  ⟨s.eax.setWidth 64, fun i => packWords ts a i.val⟩

def wordRet : (t : Option Ty) → Word → Result t
  | none, _ => ()
  | some t, r => r.setWidth t.width

/-- Syscall arguments remain live after an ordinary syscall. -/
def linuxSaved : List Reg :=
  .rsp :: sysv64.calleeSaved ++ (List.finRange 6).map Linux.Entry.syscall.reg

/-- Observe the continuation of an unprefixed two-byte SYSCALL instruction.
Fetching that instruction and any kernel effects are separate obligations. -/
def resumed (before after : State) : Bool :=
  after.rip == before.rip + 2 &&
    linuxSaved.all (fun reg => after.read reg == before.read reg)

variable {env : Env}

/-- Check the actual EAX, exact catalogue prototype and preserved GPRs. -/
def observeLinux? (site : Site env) (before after : State) :
    Option (site.decl.sig.Args × site.decl.sig.Ret) := do
  let raw := Linux.observe .syscall before
  let s ← Linux.select .syscall raw.eax
  guard (linuxDecl? s == some site.decl && resumed before after)
  return (packetArgs site.decl.sig.params raw, wordRet site.decl.sig.result (after.read .rax))

end Silmaril.SSA.SQLite.CallsABI.X64
