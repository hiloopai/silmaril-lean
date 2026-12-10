module

public import Silmaril.Machine.ArchFragment.Codec.Thms
public import Silmaril.X86.CPUID.Defs
public import Silmaril.X86.Basic

set_option warn.classDefReducibility false

/-!
# x86 register sets and register-file views

This is the x86 instance of the generic architecture-fragment API.  Register names are views,
not independent storage cells: the subregisters of a GPR and XMM/YMM/ZMM aliases all project
from the same physical carrier.  `RegisterSet` is a Boolean predicate, so named sets and
arbitrary unions/subsets share one exact observation type.
-/

@[expose] public section

namespace Silmaril.X86.CPUID

open Silmaril.Machine.ArchFragment

/-- The sixteen physical general-purpose registers used by all integer aliases. -/
inductive Gpr64 where
  | rax | rbx | rcx | rdx | rsp | rbp | rsi | rdi
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

inductive Segment where
  | cs | ds | es | fs | gs | ss
  deriving DecidableEq, Repr

inductive Control where
  | cr0 | cr2 | cr3 | cr4 | cr8
  deriving DecidableEq, Repr

inductive Debug where
  | dr0 | dr1 | dr2 | dr3 | dr6 | dr7
  deriving DecidableEq, Repr

/-- x86 register names, including all architecturally relevant aliases. -/
inductive Register where
  | rax | rbx | rcx | rdx | rsp | rbp | rsi | rdi
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  | eax | ebx | ecx | edx | esp | ebp | esi | edi
  | r8d | r9d | r10d | r11d | r12d | r13d | r14d | r15d
  | ax | bx | cx | dx | sp | bp | si | di
  | r8w | r9w | r10w | r11w | r12w | r13w | r14w | r15w
  | al | bl | cl | dl | spl | bpl | sil | dil
  | r8b | r9b | r10b | r11b | r12b | r13b | r14b | r15b
  | ah | bh | ch | dh
  | rip | rflags
  | segment (s : Segment)
  | control (c : Control)
  | debug (d : Debug)
  | xmm (i : Fin 32)
  | ymm (i : Fin 32)
  | zmm (i : Fin 32)
  | mm (i : Fin 8)
  | st (i : Fin 8)
  | mxcsr | fpuControl | fpuStatus | fpuTag
  | gdtr | idtr | ldtr | tr
  deriving DecidableEq, Repr

namespace Register

/-- The physical GPR backing an integer register view. -/
def gpr : Register → Option Gpr64
  | .rax => some .rax | .rbx => some .rbx | .rcx => some .rcx | .rdx => some .rdx
  | .rsp => some .rsp | .rbp => some .rbp | .rsi => some .rsi | .rdi => some .rdi
  | .r8 => some .r8 | .r9 => some .r9 | .r10 => some .r10 | .r11 => some .r11
  | .r12 => some .r12 | .r13 => some .r13 | .r14 => some .r14 | .r15 => some .r15
  | .eax => some .rax | .ebx => some .rbx | .ecx => some .rcx | .edx => some .rdx
  | .esp => some .rsp | .ebp => some .rbp | .esi => some .rsi | .edi => some .rdi
  | .r8d => some .r8 | .r9d => some .r9 | .r10d => some .r10 | .r11d => some .r11
  | .r12d => some .r12 | .r13d => some .r13 | .r14d => some .r14 | .r15d => some .r15
  | .ax => some .rax | .bx => some .rbx | .cx => some .rcx | .dx => some .rdx
  | .sp => some .rsp | .bp => some .rbp | .si => some .rsi | .di => some .rdi
  | .r8w => some .r8 | .r9w => some .r9 | .r10w => some .r10 | .r11w => some .r11
  | .r12w => some .r12 | .r13w => some .r13 | .r14w => some .r14 | .r15w => some .r15
  | .al => some .rax | .bl => some .rbx | .cl => some .rcx | .dl => some .rdx
  | .spl => some .rsp | .bpl => some .rbp | .sil => some .rsi | .dil => some .rdi
  | .r8b => some .r8 | .r9b => some .r9 | .r10b => some .r10 | .r11b => some .r11
  | .r12b => some .r12 | .r13b => some .r13 | .r14b => some .r14 | .r15b => some .r15
  | .ah => some .rax | .bh => some .rbx | .ch => some .rcx | .dh => some .rdx
  | _ => none

def width : Register → Nat
  | .rax | .rbx | .rcx | .rdx | .rsp | .rbp | .rsi | .rdi
  | .r8 | .r9 | .r10 | .r11 | .r12 | .r13 | .r14 | .r15
  | .rip | .rflags | .control _ | .debug _ => 64
  | .eax | .ebx | .ecx | .edx | .esp | .ebp | .esi | .edi
  | .r8d | .r9d | .r10d | .r11d | .r12d | .r13d | .r14d | .r15d
  | .mxcsr | .fpuControl | .fpuStatus | .fpuTag => 32
  | .ax | .bx | .cx | .dx | .sp | .bp | .si | .di
  | .r8w | .r9w | .r10w | .r11w | .r12w | .r13w | .r14w | .r15w
  | .segment _ | .ldtr | .tr => 16
  | .al | .bl | .cl | .dl | .spl | .bpl | .sil | .dil
  | .r8b | .r9b | .r10b | .r11b | .r12b | .r13b | .r14b | .r15b
  | .ah | .bh | .ch | .dh => 8
  | .xmm _ => 128
  | .ymm _ => 256
  | .zmm _ => 512
  | .mm _ => 64
  | .st _ | .gdtr | .idtr => 80

/-- The correctly sized value of a named register. -/
def Value : Register → Type
  | .rax | .rbx | .rcx | .rdx | .rsp | .rbp | .rsi | .rdi
  | .r8 | .r9 | .r10 | .r11 | .r12 | .r13 | .r14 | .r15
  | .rip | .rflags | .control _ | .debug _ | .mm _ => BitVec 64
  | .eax | .ebx | .ecx | .edx | .esp | .ebp | .esi | .edi
  | .r8d | .r9d | .r10d | .r11d | .r12d | .r13d | .r14d | .r15d
  | .mxcsr | .fpuControl | .fpuStatus | .fpuTag => BitVec 32
  | .ax | .bx | .cx | .dx | .sp | .bp | .si | .di
  | .r8w | .r9w | .r10w | .r11w | .r12w | .r13w | .r14w | .r15w
  | .segment _ | .ldtr | .tr => BitVec 16
  | .al | .bl | .cl | .dl | .spl | .bpl | .sil | .dil
  | .r8b | .r9b | .r10b | .r11b | .r12b | .r13b | .r14b | .r15b
  | .ah | .bh | .ch | .dh => BitVec 8
  | .xmm _ => BitVec 128
  | .ymm _ => BitVec 256
  | .zmm _ => BitVec 512
  | .st _ | .gdtr | .idtr => BitVec 80

end Register

/-- A typed x86 register observation. -/
abbrev Registers (S : Register → Bool) :=
  Silmaril.Machine.ArchFragment.Registers Register Register.Value S

namespace RegisterSet

/-- An arbitrary register set made from a decidable predicate. -/
def ofPred (p : Register → Prop) [DecidablePred p] : Register → Bool :=
  fun r => decide (p r)

def union (S T : Register → Bool) : Register → Bool := fun r => S r || T r
def inter (S T : Register → Bool) : Register → Bool := fun r => S r && T r
def diff (S T : Register → Bool) : Register → Bool := fun r => S r && !T r

def all : Register → Bool := fun _ => true

def gpr64 : Register → Bool
  | .rax | .rbx | .rcx | .rdx | .rsp | .rbp | .rsi | .rdi
  | .r8 | .r9 | .r10 | .r11 | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

def gpr32 : Register → Bool
  | .eax | .ebx | .ecx | .edx | .esp | .ebp | .esi | .edi
  | .r8d | .r9d | .r10d | .r11d | .r12d | .r13d | .r14d | .r15d => true
  | _ => false

def gpr16 : Register → Bool
  | .ax | .bx | .cx | .dx | .sp | .bp | .si | .di
  | .r8w | .r9w | .r10w | .r11w | .r12w | .r13w | .r14w | .r15w => true
  | _ => false

def gpr8 : Register → Bool
  | .al | .bl | .cl | .dl | .spl | .bpl | .sil | .dil
  | .r8b | .r9b | .r10b | .r11b | .r12b | .r13b | .r14b | .r15b
  | .ah | .bh | .ch | .dh => true
  | _ => false

def pointer : Register → Bool
  | .rip => true
  | .rsp | .rbp | .rsi | .rdi => true
  | _ => false

/-- The instruction pointer and stack/frame/index pointer views. -/
def pointers : Register → Bool
  | .rip | .rsp | .rbp | .rsi | .rdi => true
  | _ => false

/-- Segment selectors. -/
def segments : Register → Bool
  | .segment _ => true
  | _ => false

/-- Control registers. -/
def controls : Register → Bool
  | .control _ => true
  | _ => false

/-- Debug registers. -/
def debug : Register → Bool
  | .debug _ => true
  | _ => false

/-- Arithmetic and machine flags. -/
def flags : Register → Bool
  | .rflags => true
  | _ => false

/-- SIMD aliases, including XMM, YMM and ZMM views of one physical family. -/
def simd : Register → Bool
  | .xmm _ | .ymm _ | .zmm _ => true
  | _ => false

def xmm : Register → Bool
  | .xmm _ => true
  | _ => false

def ymm : Register → Bool
  | .ymm _ => true
  | _ => false

def zmm : Register → Bool
  | .zmm _ => true
  | _ => false

def mmx : Register → Bool
  | .mm _ => true
  | _ => false

def x87 : Register → Bool
  | .st _ | .fpuControl | .fpuStatus | .fpuTag => true
  | _ => false

def system : Register → Bool
  | .control _ | .debug _ | .segment _ | .gdtr | .idtr | .ldtr | .tr => true
  | _ => false

def generalPurpose : Register → Bool :=
  union (union (union gpr64 gpr32) (union gpr16 gpr8)) pointers

/-- System V AMD64 integer argument locations. -/
def abiIntArgs : Register → Bool
  | .rdi | .rsi | .rdx | .rcx | .r8 | .r9 => true
  | _ => false

/-- System V AMD64 integer result locations. -/
def abiIntReturns : Register → Bool
  | .rax | .rdx => true
  | _ => false

/-- Descriptive aliases for the named OSDev register families. -/
abbrev controlRegisters := controls
abbrev debugRegisters := debug
abbrev segmentRegisters := segments
abbrev flagRegisters := flags
abbrev simdRegisters := simd
abbrev x87Registers := x87

/-- The general-purpose aliases as one named family. -/
abbrev gpr := generalPurpose

def cpuid0 : Register → Bool :=
  ofPred (fun r => r = .ebx ∨ r = .ecx ∨ r = .edx)

def cpuid1 : Register → Bool :=
  ofPred (fun r => r = .eax ∨ r = .ebx ∨ r = .ecx ∨ r = .edx)

def cpuidInput : Register → Bool :=
  ofPred (fun r => r = .eax ∨ r = .ecx)

def cpuidOutput : Register → Bool := cpuid1

def subset (S T : Register → Bool) : Prop := RegisterSubset S T

def includes (S T : Register → Bool) : Register → Bool := union S T

theorem subset_union_left (S T : Register → Bool) : subset S (union S T) := by
  intro r h
  simp only [union, Bool.or_eq_true]
  exact Or.inl h

theorem subset_union_right (S T : Register → Bool) : subset T (union S T) := by
  intro r h
  simp only [union, Bool.or_eq_true]
  exact Or.inr h

theorem cpuid1_subset_all : subset cpuid1 all := by
  intro r _
  rfl

end RegisterSet

/-- A physical x86 register file.  Aliases are views of these backing cells. -/
structure RegisterFile where
  gpr : Gpr64 → BitVec 64
  rip : BitVec 64
  flags : BitVec 64
  segments : Segment → BitVec 16
  controls : Control → BitVec 64
  debug : Debug → BitVec 64
  zmm : Fin 32 → BitVec 512
  mmx : Fin 8 → BitVec 64
  x87 : Fin 8 → BitVec 80
  mxcsr : BitVec 32
  fpuControl : BitVec 32
  fpuStatus : BitVec 32
  fpuTag : BitVec 32
  gdtr : BitVec 80
  idtr : BitVec 80
  ldtr : BitVec 16
  tr : BitVec 16
  deriving Inhabited

namespace RegisterFile

def empty : RegisterFile := default

def readGpr32 (f : RegisterFile) (r : Gpr64) : BitVec 32 := (f.gpr r).extractLsb' 0 32
def readGpr16 (f : RegisterFile) (r : Gpr64) : BitVec 16 := (f.gpr r).extractLsb' 0 16
def readGpr8 (f : RegisterFile) (r : Gpr64) : BitVec 8 := (f.gpr r).extractLsb' 0 8
def readGprHigh8 (f : RegisterFile) (r : Gpr64) : BitVec 8 := (f.gpr r).extractLsb' 8 8

def read : (f : RegisterFile) → (r : Register) → Register.Value r
  | f, .rax => f.gpr .rax | f, .rbx => f.gpr .rbx | f, .rcx => f.gpr .rcx | f, .rdx => f.gpr .rdx
  | f, .rsp => f.gpr .rsp | f, .rbp => f.gpr .rbp | f, .rsi => f.gpr .rsi | f, .rdi => f.gpr .rdi
  | f, .r8 => f.gpr .r8 | f, .r9 => f.gpr .r9 | f, .r10 => f.gpr .r10 | f, .r11 => f.gpr .r11
  | f, .r12 => f.gpr .r12 | f, .r13 => f.gpr .r13 | f, .r14 => f.gpr .r14 | f, .r15 => f.gpr .r15
  | f, .eax => f.readGpr32 .rax | f, .ebx => f.readGpr32 .rbx | f, .ecx => f.readGpr32 .rcx | f, .edx => f.readGpr32 .rdx
  | f, .esp => f.readGpr32 .rsp | f, .ebp => f.readGpr32 .rbp | f, .esi => f.readGpr32 .rsi | f, .edi => f.readGpr32 .rdi
  | f, .r8d => f.readGpr32 .r8 | f, .r9d => f.readGpr32 .r9 | f, .r10d => f.readGpr32 .r10 | f, .r11d => f.readGpr32 .r11
  | f, .r12d => f.readGpr32 .r12 | f, .r13d => f.readGpr32 .r13 | f, .r14d => f.readGpr32 .r14 | f, .r15d => f.readGpr32 .r15
  | f, .ax => f.readGpr16 .rax | f, .bx => f.readGpr16 .rbx | f, .cx => f.readGpr16 .rcx | f, .dx => f.readGpr16 .rdx
  | f, .sp => f.readGpr16 .rsp | f, .bp => f.readGpr16 .rbp | f, .si => f.readGpr16 .rsi | f, .di => f.readGpr16 .rdi
  | f, .r8w => f.readGpr16 .r8 | f, .r9w => f.readGpr16 .r9 | f, .r10w => f.readGpr16 .r10 | f, .r11w => f.readGpr16 .r11
  | f, .r12w => f.readGpr16 .r12 | f, .r13w => f.readGpr16 .r13 | f, .r14w => f.readGpr16 .r14 | f, .r15w => f.readGpr16 .r15
  | f, .al => f.readGpr8 .rax | f, .bl => f.readGpr8 .rbx | f, .cl => f.readGpr8 .rcx | f, .dl => f.readGpr8 .rdx
  | f, .spl => f.readGpr8 .rsp | f, .bpl => f.readGpr8 .rbp | f, .sil => f.readGpr8 .rsi | f, .dil => f.readGpr8 .rdi
  | f, .r8b => f.readGpr8 .r8 | f, .r9b => f.readGpr8 .r9 | f, .r10b => f.readGpr8 .r10 | f, .r11b => f.readGpr8 .r11
  | f, .r12b => f.readGpr8 .r12 | f, .r13b => f.readGpr8 .r13 | f, .r14b => f.readGpr8 .r14 | f, .r15b => f.readGpr8 .r15
  | f, .ah => f.readGprHigh8 .rax | f, .bh => f.readGprHigh8 .rbx | f, .ch => f.readGprHigh8 .rcx | f, .dh => f.readGprHigh8 .rdx
  | f, .rip => f.rip | f, .rflags => f.flags
  | f, .segment s => f.segments s | f, .control c => f.controls c | f, .debug d => f.debug d
  | f, .xmm i => (f.zmm i).extractLsb' 0 128 | f, .ymm i => (f.zmm i).extractLsb' 0 256 | f, .zmm i => f.zmm i
  | f, .mm i => f.mmx i | f, .st i => f.x87 i | f, .mxcsr => f.mxcsr
  | f, .fpuControl => f.fpuControl | f, .fpuStatus => f.fpuStatus | f, .fpuTag => f.fpuTag
  | f, .gdtr => f.gdtr | f, .idtr => f.idtr | f, .ldtr => f.ldtr | f, .tr => f.tr

def putGpr (f : RegisterFile) (r : Gpr64) (v : BitVec 64) : RegisterFile :=
  { f with gpr := Function.update f.gpr r v }

def lowPut {n m : Nat} (old : BitVec (n + m)) (v : BitVec m) : BitVec (n + m) :=
  old.extractLsb' m n ++ v

def write : (f : RegisterFile) → (r : Register) → Register.Value r → RegisterFile
  | f, .rax, v => f.putGpr .rax v | f, .rbx, v => f.putGpr .rbx v | f, .rcx, v => f.putGpr .rcx v | f, .rdx, v => f.putGpr .rdx v
  | f, .rsp, v => f.putGpr .rsp v | f, .rbp, v => f.putGpr .rbp v | f, .rsi, v => f.putGpr .rsi v | f, .rdi, v => f.putGpr .rdi v
  | f, .r8, v => f.putGpr .r8 v | f, .r9, v => f.putGpr .r9 v | f, .r10, v => f.putGpr .r10 v | f, .r11, v => f.putGpr .r11 v
  | f, .r12, v => f.putGpr .r12 v | f, .r13, v => f.putGpr .r13 v | f, .r14, v => f.putGpr .r14 v | f, .r15, v => f.putGpr .r15 v
  | f, .eax, v => f.putGpr .rax (BitVec.setWidth 64 v) | f, .ebx, v => f.putGpr .rbx (BitVec.setWidth 64 v)
  | f, .ecx, v => f.putGpr .rcx (BitVec.setWidth 64 v) | f, .edx, v => f.putGpr .rdx (BitVec.setWidth 64 v)
  | f, .esp, v => f.putGpr .rsp (BitVec.setWidth 64 v) | f, .ebp, v => f.putGpr .rbp (BitVec.setWidth 64 v)
  | f, .esi, v => f.putGpr .rsi (BitVec.setWidth 64 v) | f, .edi, v => f.putGpr .rdi (BitVec.setWidth 64 v)
  | f, .r8d, v => f.putGpr .r8 (BitVec.setWidth 64 v) | f, .r9d, v => f.putGpr .r9 (BitVec.setWidth 64 v)
  | f, .r10d, v => f.putGpr .r10 (BitVec.setWidth 64 v) | f, .r11d, v => f.putGpr .r11 (BitVec.setWidth 64 v)
  | f, .r12d, v => f.putGpr .r12 (BitVec.setWidth 64 v) | f, .r13d, v => f.putGpr .r13 (BitVec.setWidth 64 v)
  | f, .r14d, v => f.putGpr .r14 (BitVec.setWidth 64 v) | f, .r15d, v => f.putGpr .r15 (BitVec.setWidth 64 v)
  | f, .ax, v => f.putGpr .rax (lowPut (f.gpr .rax) v) | f, .bx, v => f.putGpr .rbx (lowPut (f.gpr .rbx) v)
  | f, .cx, v => f.putGpr .rcx (lowPut (f.gpr .rcx) v) | f, .dx, v => f.putGpr .rdx (lowPut (f.gpr .rdx) v)
  | f, .sp, v => f.putGpr .rsp (lowPut (f.gpr .rsp) v) | f, .bp, v => f.putGpr .rbp (lowPut (f.gpr .rbp) v)
  | f, .si, v => f.putGpr .rsi (lowPut (f.gpr .rsi) v) | f, .di, v => f.putGpr .rdi (lowPut (f.gpr .rdi) v)
  | f, .r8w, v => f.putGpr .r8 (lowPut (f.gpr .r8) v) | f, .r9w, v => f.putGpr .r9 (lowPut (f.gpr .r9) v)
  | f, .r10w, v => f.putGpr .r10 (lowPut (f.gpr .r10) v) | f, .r11w, v => f.putGpr .r11 (lowPut (f.gpr .r11) v)
  | f, .r12w, v => f.putGpr .r12 (lowPut (f.gpr .r12) v) | f, .r13w, v => f.putGpr .r13 (lowPut (f.gpr .r13) v)
  | f, .r14w, v => f.putGpr .r14 (lowPut (f.gpr .r14) v) | f, .r15w, v => f.putGpr .r15 (lowPut (f.gpr .r15) v)
  | f, .al, v => f.putGpr .rax (lowPut (f.gpr .rax) v) | f, .bl, v => f.putGpr .rbx (lowPut (f.gpr .rbx) v)
  | f, .cl, v => f.putGpr .rcx (lowPut (f.gpr .rcx) v) | f, .dl, v => f.putGpr .rdx (lowPut (f.gpr .rdx) v)
  | f, .spl, v => f.putGpr .rsp (lowPut (f.gpr .rsp) v) | f, .bpl, v => f.putGpr .rbp (lowPut (f.gpr .rbp) v)
  | f, .sil, v => f.putGpr .rsi (lowPut (f.gpr .rsi) v) | f, .dil, v => f.putGpr .rdi (lowPut (f.gpr .rdi) v)
  | f, .r8b, v => f.putGpr .r8 (lowPut (f.gpr .r8) v) | f, .r9b, v => f.putGpr .r9 (lowPut (f.gpr .r9) v)
  | f, .r10b, v => f.putGpr .r10 (lowPut (f.gpr .r10) v) | f, .r11b, v => f.putGpr .r11 (lowPut (f.gpr .r11) v)
  | f, .r12b, v => f.putGpr .r12 (lowPut (f.gpr .r12) v) | f, .r13b, v => f.putGpr .r13 (lowPut (f.gpr .r13) v)
  | f, .r14b, v => f.putGpr .r14 (lowPut (f.gpr .r14) v) | f, .r15b, v => f.putGpr .r15 (lowPut (f.gpr .r15) v)
  | f, .ah, v => f.putGpr .rax (BitVec.append (BitVec.append ((f.gpr .rax).extractLsb' 16 48) (BitVec.setWidth 8 v)) ((f.gpr .rax).extractLsb' 0 8))
  | f, .bh, v => f.putGpr .rbx (BitVec.append (BitVec.append ((f.gpr .rbx).extractLsb' 16 48) (BitVec.setWidth 8 v)) ((f.gpr .rbx).extractLsb' 0 8))
  | f, .ch, v => f.putGpr .rcx (BitVec.append (BitVec.append ((f.gpr .rcx).extractLsb' 16 48) (BitVec.setWidth 8 v)) ((f.gpr .rcx).extractLsb' 0 8))
  | f, .dh, v => f.putGpr .rdx (BitVec.append (BitVec.append ((f.gpr .rdx).extractLsb' 16 48) (BitVec.setWidth 8 v)) ((f.gpr .rdx).extractLsb' 0 8))
  | f, .rip, v => { f with rip := v } | f, .rflags, v => { f with flags := v }
  | f, .segment s, v => { f with segments := Function.update f.segments s v }
  | f, .control c, v => { f with controls := Function.update f.controls c v }
  | f, .debug d, v => { f with debug := Function.update f.debug d v }
  | f, .xmm i, v => { f with zmm := Function.update f.zmm i (lowPut (f.zmm i) v) }
  | f, .ymm i, v => { f with zmm := Function.update f.zmm i (BitVec.setWidth 512 v) }
  | f, .zmm i, v => { f with zmm := Function.update f.zmm i v }
  | f, .mm i, v => { f with mmx := Function.update f.mmx i v }
  | f, .st i, v => { f with x87 := Function.update f.x87 i v }
  | f, .mxcsr, v => { f with mxcsr := v } | f, .fpuControl, v => { f with fpuControl := v }
  | f, .fpuStatus, v => { f with fpuStatus := v } | f, .fpuTag, v => { f with fpuTag := v }
  | f, .gdtr, v => { f with gdtr := v } | f, .idtr, v => { f with idtr := v }
  | f, .ldtr, v => { f with ldtr := v } | f, .tr, v => { f with tr := v }

instance : CompleteFile RegisterFile Register Register.Value where
  read := read

instance (S : Register → Bool) : Implements RegisterFile Register Register.Value S where
  read f := fun r => read f r.1

@[simp] theorem write_eax_zero_ext (f : RegisterFile) (v : BitVec 32) :
    (write f .eax v).gpr .rax = v.setWidth 64 := by
  simp [write, putGpr, Function.update]

@[simp] theorem write_ymm_zero_ext (f : RegisterFile) (i : Fin 32) (v : BitVec 256) :
    (write f (.ymm i) v).zmm i = v.setWidth 512 := by
  simp [write, Function.update]

end RegisterFile

/-- A physical register file with arbitrary framed machine state. -/
structure WithExtra (Extra : Type) where
  regs : RegisterFile
  extra : Extra

namespace WithExtra

variable {Extra : Type}

def write (s : WithExtra Extra) (r : Register) (v : Register.Value r) : WithExtra Extra :=
  { s with regs := RegisterFile.write s.regs r v }

@[simp] theorem write_extra (s : WithExtra Extra) (r : Register) (v : Register.Value r) :
    (write s r v).extra = s.extra := rfl

end WithExtra


namespace Gpr64

def toMachine : Gpr64 → Silmaril.X86.Reg
  | .rax => .rax | .rbx => .rbx | .rcx => .rcx | .rdx => .rdx
  | .rsp => .rsp | .rbp => .rbp | .rsi => .rsi | .rdi => .rdi
  | .r8 => .r8 | .r9 => .r9 | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

end Gpr64

namespace RegisterFile

/-- Project the existing x86 state into the richer register carrier.  Unsupported architectural
families are initialized to zero; the GPRs and RIP are lossless projections. -/
def ofState (s : Silmaril.X86.State) : RegisterFile where
  gpr r := s.read r.toMachine
  rip := s.rip
  flags := 0
  segments := fun _ => 0
  controls := fun _ => 0
  debug := fun _ => 0
  zmm := fun _ => 0
  mmx := fun _ => 0
  x87 := fun _ => 0
  mxcsr := 0
  fpuControl := 0
  fpuStatus := 0
  fpuTag := 0
  gdtr := 0
  idtr := 0
  ldtr := 0
  tr := 0

@[simp] theorem ofState_gpr (s : Silmaril.X86.State) (r : Gpr64) :
    (ofState s).gpr r = s.read r.toMachine := rfl

@[simp] theorem ofState_rip (s : Silmaril.X86.State) :
    (ofState s).rip = s.rip := rfl

end RegisterFile

/-- The four output registers of one CPUID execution, in architectural order. -/
structure CPUIDRegisters where
  eax : BitVec 32
  ebx : BitVec 32
  ecx : BitVec 32
  edx : BitVec 32
  deriving DecidableEq, Repr

/-- The vendor subset of a CPUID result. -/
structure CPUID0Registers where
  ebx : BitVec 32
  edx : BitVec 32
  ecx : BitVec 32
  deriving DecidableEq, Repr

/-- The input registers sampled by CPUID. -/
structure CPUIDInputRegisters where
  eax : BitVec 32
  ecx : BitVec 32
  deriving DecidableEq, Repr

namespace RegisterFile

def cpuidRegisters (f : RegisterFile) : CPUIDRegisters :=
  ⟨f.read .eax, f.read .ebx, f.read .ecx, f.read .edx⟩

def cpuid0Registers (f : RegisterFile) : CPUID0Registers :=
  ⟨f.read .ebx, f.read .edx, f.read .ecx⟩

def cpuidInputRegisters (f : RegisterFile) : CPUIDInputRegisters :=
  ⟨f.read .eax, f.read .ecx⟩

/-- The physical projection used by the byte-faithful CPUID model. -/
def cpuidState (s : Silmaril.X86.State) : CPUIDRegisters :=
  (ofState s).cpuidRegisters

end RegisterFile

end Silmaril.X86.CPUID
