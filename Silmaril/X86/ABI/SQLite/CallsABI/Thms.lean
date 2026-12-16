module

public import Silmaril.X86.ABI.SQLite.CallsABI.Linux
import Silmaril.Proofs.X86.ABI.SQLite.CallsABI.SysV
import Silmaril.Proofs.X86.ABI.SQLite.CallsABI.Linux

/-! x86-64 call boundary decoders and finite-summary validation. -/

public section
namespace Silmaril.SSA.SQLite.CallsABI.X64

open Silmaril.X86 (Word State Reg)
open Silmaril.X86.ABI Silmaril.Machine.SystemV.Abi

/-- The Linux selector and fourth argument have different roles from RCX in SysV. -/
theorem fourth_slot :
    Silmaril.X86.sysv64.intArgRegs[3]? = some .rcx ∧ Linux.Entry.syscall.reg 3 = .r10 :=
  by decide +kernel

/-- Exhaustive GPR clobbers, excluding the separate SysV stack equation. -/
theorem clobbers (reg : Reg) :
    (clobber .sysv64 reg = true ↔ reg ∈ [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]) ∧
    (clobber .linux64 reg = true ↔ reg ∈ [.rax, .rcx, .r11]) := by
  cases reg <;> decide +kernel

/-- A scalar round trip preserves all meaningful bits. -/
theorem unpack_pack (t : Ty) (x : t.Val) : unpack t (pack t x) = x :=
  Proofs.X86.ABI.SQLite.CallsABI.unpack_pack t x

/-- All arguments are preserved in order. -/
theorem unpack_pack_args (ts : List Ty) (a : Vals ts) :
    unpackArgs ts (packArgs ts a) = a :=
  Proofs.X86.ABI.SQLite.CallsABI.unpack_pack_args ts a

/-- Void or a scalar result round trips. -/
theorem unpack_pack_ret (o : Option Ty) (r : Result o) :
    unpackRet o (packRet o r) = r :=
  Proofs.X86.ABI.SQLite.CallsABI.unpack_pack_ret o r

/-- The native entry and return contracts imply successful decoding of the exact SSA packet. -/
theorem observe_sysv {env : Env} (site : Site env) (links : Bindings)
    {call : Ffi.Call} {final : Ffi.State} {writes : Ffi.Footprint} {apart : Nat → Nat → Prop}
    {a : site.decl.sig.Args} {r : site.decl.sig.Ret}
    (abi : site.decl.abi = .sysv64)
    (target : links.address? site.decl.target = some call.entry)
    (pre : SysV.Precondition (sysvSig site.decl.sig) (sysvArgs _ a) call apart)
    (post : SysV.Postcondition (sysvSig site.decl.sig) (sysvRet _ r) call final writes) :
    observeSysV? site links call final = some (a, r) :=
  Proofs.X86.ABI.SQLite.CallsABI.observe_sysv site links abi target pre post

/-- Recover the native return and explicit memory frame for a direct result. -/
theorem sysv_frame {s : Sig} {r : s.Ret} {call : Ffi.Call} {final : Ffi.State}
    {writes : Ffi.Footprint}
    (post : SysV.Postcondition (sysvSig s) (sysvRet s r) call final writes)
    (storage : call.resultStorage = none) :
    Ffi.Return call final ∧ Ffi.Frame writes call final ∧
    ∀ reg, reg ≠ .rsp → clobber .sysv64 reg = false →
      final.machine.core.read reg = call.initial.machine.core.read reg :=
  Proofs.X86.ABI.SQLite.CallsABI.sysv_frame post storage

/-- Success identifies the PC. For an indirect call it must equal the permitted address. -/
theorem sysv_target {env : Env} (site : Site env) (links : Bindings)
    {call : Ffi.Call} {final : Ffi.State} {x : site.decl.sig.Args × site.decl.sig.Ret}
    (ok : observeSysV? site links call final = some x) :
    site.decl.abi = .sysv64 ∧ links.address? site.decl.target = some call.initial.machine.core.rip ∧
      final.machine.core.rip = call.exit :=
  Proofs.X86.ABI.SQLite.CallsABI.sysv_target site links ok

/-- Exact comparison of a captured packet, its effects and an executable summary. -/
theorem agrees_iff {W E : Type} [DecidableEq E] [DecidableEq W] (s : Sig) (f : Summary s W E)
    (a : s.Args) (w : W) (tr : List E) (w' : W) (obs : Option (s.Args × s.Ret)) :
    agrees s f a w tr w' obs = true ↔
      ∃ r, obs = some (a, r) ∧ (Contract.ofSummary f).run a w tr r w' :=
  Proofs.X86.ABI.SQLite.CallsABI.agrees_iff s f a w tr w' obs

/-- The low bits in each occupied slot recover the typed argument. -/
theorem packet_roundtrip (s : Linux.Signature) (ts : List Ty) (a : Vals ts)
    (fits : ts.length ≤ 6) : packetArgs ts (packet s ts a) = a :=
  Proofs.X86.ABI.SQLite.CallsABI.packet_roundtrip s ts a fits

/-- A matching native packet installed with the Linux register codec decodes on resumption. -/
theorem observe_installed {env : Env} (site : Site env) (s : Linux.Signature)
    (selected : Linux.select .syscall s.eax = some s) (shape : linuxDecl? s = some site.decl)
    (a : site.decl.sig.Args) (before after : State)
    (ok : resumed (Linux.install .syscall (packet s site.decl.sig.params a) before) after) :
    observeLinux? site (Linux.install .syscall (packet s site.decl.sig.params a) before) after =
      some (a, wordRet site.decl.sig.result (after.read .rax)) :=
  Proofs.X86.ABI.SQLite.CallsABI.observe_installed site s selected shape a before after ok

/-- The preserved list is exhaustive for the returning syscall profile. -/
theorem linux_saved (reg : Reg) :
    reg ∈ linuxSaved ↔ clobber .linux64 reg = false :=
  Proofs.X86.ABI.SQLite.CallsABI.linux_saved reg

/-- Decoding entails catalogue selection and preservation of every non-clobbered GPR. -/
theorem linux_selected {env : Env} (site : Site env) {before after : State}
    {a : site.decl.sig.Args} {r : site.decl.sig.Ret}
    (ok : observeLinux? site before after = some (a, r)) :
    ∃ s, Linux.select .syscall (Linux.observe .syscall before).eax = some s ∧
      linuxDecl? s = some site.decl ∧
      a = packetArgs site.decl.sig.params (Linux.observe .syscall before) ∧
      r = wordRet site.decl.sig.result (after.read .rax) ∧ after.rip = before.rip + 2 ∧
      ∀ reg, clobber .linux64 reg = false → after.read reg = before.read reg :=
  Proofs.X86.ABI.SQLite.CallsABI.linux_selected site ok

/-- Success identifies the native catalogue row, control flow, selector and ordered wire types. -/
theorem linux_prototype {s : Linux.Signature} {d : Decl} (ok : linuxDecl? s = some d) :
    s.mode = .native ∧ s.availability = .vector ∧ s.flow = .ordinary ∧
      d.target = .syscall s.number ∧ d.abi = .linux64 ∧ d.sig.result = some .i64 ∧
      s.prototype.fields.mapM (fun f => wireTy? f.wire) = some d.sig.params :=
  Proofs.X86.ABI.SQLite.CallsABI.linux_prototype ok

end Silmaril.SSA.SQLite.CallsABI.X64
