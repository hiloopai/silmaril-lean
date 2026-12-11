module

public import Silmaril.Machine.ArchFragment.Codec.Defs
public import Silmaril.X86.Basic

/-! Typed x86 register names. A name describes an observation, without
implying machine availability or that two names occupy disjoint storage. -/

@[expose] public section
namespace Silmaril.X86.Registers

/-- Reuse the ISA's hardware-numbered bank. Only its first four entries
have a high byte (AH, CH, DH, BH, in that order). -/
inductive GprView where
  | q (r : Reg) | d (r : Reg) | w (r : Reg) | lo (r : Reg) | hi (i : Fin 4)
  deriving DecidableEq, Repr

def GprView.parent : GprView → Reg
  | .q r | .d r | .w r | .lo r => r
  | .hi i => Reg.ofBitVec (BitVec.ofNat 4 i.val)

def GprView.width : GprView → Nat
  | .q _ => 64
  | .d _ => 32
  | .w _ => 16
  | .lo _ | .hi _ => 8

def GprView.read (bank : Reg → Word) : (r : GprView) → BitVec r.width
  | .q r => bank r
  | .d r => (bank r).setWidth 32
  | .w r => (bank r).setWidth 16
  | .lo r => (bank r).setWidth 8
  | .hi i => (bank (GprView.hi i).parent).extractLsb' 8 8

inductive Segment where
  | cs | ds | es | fs | gs | ss
  deriving DecidableEq, Repr

inductive Control where
  | cr0 | cr2 | cr3 | cr4 | cr8
  deriving DecidableEq, Repr

inductive Debug where
  | dr0 | dr1 | dr2 | dr3 | dr6 | dr7
  deriving DecidableEq, Repr

/-- Historical names only. These are unrelated to the task register. -/
inductive TestReg where
  | tr3 | tr4 | tr5 | tr6 | tr7
  deriving DecidableEq, Repr

inductive SystemReg where
  | rflags | eflags | flags
  | segment (s : Segment) | control (c : Control) | debug (d : Debug) | test (t : TestReg)
  | gdtr | idtr | ldtr | tr
  deriving DecidableEq, Repr

def SystemReg.width : SystemReg → Nat
  | .rflags | .control _ | .debug _ => 64
  | .eflags | .test _ => 32
  | .flags | .segment _ | .ldtr | .tr => 16
  | .gdtr | .idtr => 80

inductive ExtendedReg where
  | xmm (i : Fin 32) | ymm (i : Fin 32) | zmm (i : Fin 32)
  | k (i : Fin 8) | mm (i : Fin 8) | st (i : Fin 8)
  | mxcsr | fpuControl | fpuStatus | fpuTag
  deriving DecidableEq, Repr

def ExtendedReg.width : ExtendedReg → Nat
  | .xmm _ => 128
  | .ymm _ => 256
  | .zmm _ => 512
  | .k _ | .mm _ => 64
  | .st _ => 80
  | .mxcsr => 32
  | .fpuControl | .fpuStatus | .fpuTag => 16

inductive Register where
  | gpr (r : GprView)
  | rip | eip | ip
  | msr (address : UInt32)
  | system (r : SystemReg)
  | extended (r : ExtendedReg)
  deriving DecidableEq, Repr

namespace Register

def width : Register → Nat
  | .gpr v => v.width
  | .rip | .msr _ => 64
  | .eip => 32
  | .ip => 16
  | .system r => r.width
  | .extended r => r.width

abbrev Value (r : Register) := BitVec r.width

abbrev rax : Register := .gpr (.q .rax)
abbrev eax : Register := .gpr (.d .rax)
abbrev ax : Register := .gpr (.w .rax)
abbrev al : Register := .gpr (.lo .rax)
abbrev ah : Register := .gpr (.hi 0)

abbrev rcx : Register := .gpr (.q .rcx)
abbrev ecx : Register := .gpr (.d .rcx)
abbrev cx : Register := .gpr (.w .rcx)
abbrev cl : Register := .gpr (.lo .rcx)
abbrev ch : Register := .gpr (.hi 1)

abbrev rdx : Register := .gpr (.q .rdx)
abbrev edx : Register := .gpr (.d .rdx)
abbrev dx : Register := .gpr (.w .rdx)
abbrev dl : Register := .gpr (.lo .rdx)
abbrev dh : Register := .gpr (.hi 2)

abbrev rbx : Register := .gpr (.q .rbx)
abbrev ebx : Register := .gpr (.d .rbx)
abbrev bx : Register := .gpr (.w .rbx)
abbrev bl : Register := .gpr (.lo .rbx)
abbrev bh : Register := .gpr (.hi 3)

abbrev rsp : Register := .gpr (.q .rsp)
abbrev esp : Register := .gpr (.d .rsp)
abbrev sp : Register := .gpr (.w .rsp)
abbrev spl : Register := .gpr (.lo .rsp)

abbrev rbp : Register := .gpr (.q .rbp)
abbrev ebp : Register := .gpr (.d .rbp)
abbrev bp : Register := .gpr (.w .rbp)
abbrev bpl : Register := .gpr (.lo .rbp)

abbrev rsi : Register := .gpr (.q .rsi)
abbrev esi : Register := .gpr (.d .rsi)
abbrev si : Register := .gpr (.w .rsi)
abbrev sil : Register := .gpr (.lo .rsi)

abbrev rdi : Register := .gpr (.q .rdi)
abbrev edi : Register := .gpr (.d .rdi)
abbrev di : Register := .gpr (.w .rdi)
abbrev dil : Register := .gpr (.lo .rdi)

abbrev r8 : Register := .gpr (.q .r8)
abbrev r8d : Register := .gpr (.d .r8)
abbrev r8w : Register := .gpr (.w .r8)
abbrev r8b : Register := .gpr (.lo .r8)

abbrev r9 : Register := .gpr (.q .r9)
abbrev r9d : Register := .gpr (.d .r9)
abbrev r9w : Register := .gpr (.w .r9)
abbrev r9b : Register := .gpr (.lo .r9)

abbrev r10 : Register := .gpr (.q .r10)
abbrev r10d : Register := .gpr (.d .r10)
abbrev r10w : Register := .gpr (.w .r10)
abbrev r10b : Register := .gpr (.lo .r10)

abbrev r11 : Register := .gpr (.q .r11)
abbrev r11d : Register := .gpr (.d .r11)
abbrev r11w : Register := .gpr (.w .r11)
abbrev r11b : Register := .gpr (.lo .r11)

abbrev r12 : Register := .gpr (.q .r12)
abbrev r12d : Register := .gpr (.d .r12)
abbrev r12w : Register := .gpr (.w .r12)
abbrev r12b : Register := .gpr (.lo .r12)

abbrev r13 : Register := .gpr (.q .r13)
abbrev r13d : Register := .gpr (.d .r13)
abbrev r13w : Register := .gpr (.w .r13)
abbrev r13b : Register := .gpr (.lo .r13)

abbrev r14 : Register := .gpr (.q .r14)
abbrev r14d : Register := .gpr (.d .r14)
abbrev r14w : Register := .gpr (.w .r14)
abbrev r14b : Register := .gpr (.lo .r14)

abbrev r15 : Register := .gpr (.q .r15)
abbrev r15d : Register := .gpr (.d .r15)
abbrev r15w : Register := .gpr (.w .r15)
abbrev r15b : Register := .gpr (.lo .r15)

abbrev rflags : Register := .system .rflags
abbrev eflags : Register := .system .eflags
abbrev flags : Register := .system .flags
abbrev gdtr : Register := .system .gdtr
abbrev idtr : Register := .system .idtr
abbrev ldtr : Register := .system .ldtr
abbrev tr : Register := .system .tr
abbrev segment (r : Segment) : Register := .system (.segment r)
abbrev control (r : Control) : Register := .system (.control r)
abbrev debug (r : Debug) : Register := .system (.debug r)
abbrev test (r : TestReg) : Register := .system (.test r)
abbrev xmm (i : Fin 32) : Register := .extended (.xmm i)
abbrev ymm (i : Fin 32) : Register := .extended (.ymm i)
abbrev zmm (i : Fin 32) : Register := .extended (.zmm i)
abbrev k (i : Fin 8) : Register := .extended (.k i)
abbrev mm (i : Fin 8) : Register := .extended (.mm i)
abbrev st (i : Fin 8) : Register := .extended (.st i)
abbrev mxcsr : Register := .extended .mxcsr
abbrev fpuControl : Register := .extended .fpuControl
abbrev fpuStatus : Register := .extended .fpuStatus
abbrev fpuTag : Register := .extended .fpuTag

abbrev efer : Register := .msr 0xc0000080
abbrev fsBase : Register := .msr 0xc0000100
abbrev gsBase : Register := .msr 0xc0000101
abbrev kernelGSBase : Register := .msr 0xc0000102

end Register

abbrev RegisterSet := Register → Bool
end Silmaril.X86.Registers

namespace Silmaril.X86
open Registers in
abbrev Registers (S : RegisterSet) := Machine.ArchFragment.Registers Register Register.Value S
end Silmaril.X86

namespace Silmaril.X86.Registers

abbrev Implements (F : Type) (S : RegisterSet) :=
  Machine.ArchFragment.Implements F Register Register.Value S

namespace RegisterSet

def all : RegisterSet := fun _ => true
abbrev names (ks : List Register) : RegisterSet := Machine.ArchFragment.Registers.names ks
abbrev subset (S T : RegisterSet) := Machine.ArchFragment.RegisterSubset S T
def union (S T : RegisterSet) : RegisterSet := fun r => S r || T r
def inter (S T : RegisterSet) : RegisterSet := fun r => S r && T r
def diff (S T : RegisterSet) : RegisterSet := fun r => S r && !T r

def gpr : RegisterSet := fun r => r matches .gpr _
def gpr64 : RegisterSet := fun r => r matches .gpr (.q _)
def gpr32 : RegisterSet := fun r => r matches .gpr (.d _)
def gpr16 : RegisterSet := fun r => r matches .gpr (.w _)
def gpr8 : RegisterSet := fun r => r matches .gpr (.lo _) | .gpr (.hi _)
def pointers : RegisterSet := fun r => r matches .rip | .eip | .ip
def segments : RegisterSet := fun r => r matches .system (.segment _)
def flags : RegisterSet := fun r => r matches .system .rflags | .system .eflags | .system .flags
def controls : RegisterSet := fun r => r matches .system (.control _)
def msrs : RegisterSet := fun r => r matches .msr _
def debug : RegisterSet := fun r => r matches .system (.debug _)
def legacyTest : RegisterSet := fun r => r matches .system (.test _)
def protectedMode : RegisterSet := fun r => r matches .system .gdtr | .system .idtr | .system .ldtr | .system .tr
def xmm : RegisterSet := fun r => r matches .extended (.xmm _)
def ymm : RegisterSet := fun r => r matches .extended (.ymm _)
def zmm : RegisterSet := fun r => r matches .extended (.zmm _)
def simd : RegisterSet := union xmm (union ymm zmm)
def masks : RegisterSet := fun r => r matches .extended (.k _)
def mmx : RegisterSet := fun r => r matches .extended (.mm _)
def x87 : RegisterSet :=
  fun r => r matches .extended (.st _) | .extended .fpuControl | .extended .fpuStatus | .extended .fpuTag

/-- The base state has six arithmetic flags, insufficient for a full FLAGS
word. FS.base is present but the FS selector is not. -/
def core : RegisterSet
  | .gpr _ | .rip | .eip | .ip => true
  | .msr addr => addr == 0xc0000100
  | _ => false

def features : RegisterSet
  | .extended _ => true
  | r => core r

end RegisterSet

def readCore (s : State) : (r : Register) → RegisterSet.core r = true → r.Value
  | .gpr v, _ => v.read s.read
  | .rip, _ => s.rip
  | .eip, _ => s.rip.setWidth 32
  | .ip, _ => s.rip.setWidth 16
  | .msr _, _ => s.fsBase
  | .system _, h => nomatch h
  | .extended _, h => nomatch h

instance : Implements State RegisterSet.core := ⟨fun s r => readCore s r.val r.property⟩

/-- Read exactly the implemented names. -/
def read (S : RegisterSet) {F : Type} [Implements F S] (f : F) : Registers S :=
  Machine.ArchFragment.Implements.read f

/-- Observe any proved subset of a carrier's implemented set. -/
def selected {F : Type} {S T : RegisterSet} [Implements F T]
    (h : S.subset T) (f : F) : Registers S :=
  Machine.ArchFragment.Registers.restrict h (Machine.ArchFragment.Implements.read f)

structure WithExtra (F Extra : Type) where
  regs : F
  extra : Extra

instance {F Extra : Type} {S : RegisterSet} [Implements F S] : Implements (WithExtra F Extra) S :=
  Machine.ArchFragment.Implements.via WithExtra.regs

/-- An extension supplies its additional observations explicitly. On shared
names, the existing file takes precedence. -/
def merge {S T : RegisterSet} (x : Registers S) (y : Registers T) :
    Registers (S.union T) := fun ⟨r, h⟩ =>
  if hs : S r then x ⟨r, hs⟩ else y ⟨r, (Bool.or_eq_true_iff.mp h).resolve_left hs⟩

/-- Install an implementation of the union given a file and extra observations.
Realizability of overlapping aliases is the supplier's responsibility. -/
abbrev supplement {F : Type} {S T : RegisterSet} [Implements F S] :
    Implements (WithExtra F (Registers T)) (S.union T) :=
  ⟨fun f => merge (Machine.ArchFragment.Implements.read f.regs) f.extra⟩

end Silmaril.X86.Registers
