module

public import Silmaril.Machine.ArchFragment.X86.StateImage.Core
public import Silmaril.Machine.ArchFragment.X86.StateImage.Codec
public import Silmaril.Machine.ArchFragment.X86.StateImage.Linux.Defs

/-! # Native Linux projections. Missing fields are never synthesized. -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage.Linux
open Silmaril.X86 (Reg Word)

inductive General where
  | entry | ptrace | signal
  deriving DecidableEq

def General.layout : General → Layout
  | .entry => ptRegs
  | .ptrace => userRegs
  | .signal => sigcontext

def regName : Reg → String
  | .rax => "ax" | .rcx => "cx" | .rdx => "dx" | .rbx => "bx"
  | .rsp => "sp" | .rbp => "bp" | .rsi => "si" | .rdi => "di"
  | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

def General.slot (g : General) (r : Reg) : Nat :=
  if g = .signal then
    match r with
    | .rax => 13 | .rcx => 14 | .rdx => 12 | .rbx => 11
    | .rsp => 15 | .rbp => 10 | .rsi => 9 | .rdi => 8
    | .r8 => 0 | .r9 => 1 | .r10 => 2 | .r11 => 3
    | .r12 => 4 | .r13 => 5 | .r14 => 6 | .r15 => 7
  else
    match r with
    | .rax => 10 | .rcx => 11 | .rdx => 12 | .rbx => 5
    | .rsp => 19 | .rbp => 4 | .rsi => 13 | .rdi => 14
    | .r8 => 9 | .r9 => 8 | .r10 => 7 | .r11 => 6
    | .r12 => 3 | .r13 => 2 | .r14 => 1 | .r15 => 0

/-- Only the low 16 bits of extended slots denote selectors.
For entry records, the caller must know whether the callee-saved slots were populated. -/
def General.core (g : General) (x : Image g.layout) : Core where
  regs r := x.bits.extractLsb' (8 * (8 * g.slot r)) 64
  rip := x.bits.extractLsb' (8 * 128) 64
  rflags := x.bits.extractLsb' (8 * (if g = .signal then 136 else 144)) 64
  cs := x.bits.extractLsb' (8 * (if g = .signal then 144 else 136)) 16
  ss := x.bits.extractLsb' (8 * (if g = .signal then 150 else 160)) 16

/-- Strict zero-extended selector profile. This does not implement genregs_set. -/
def userCore? (x : Image userRegs) : Option UserCore := do
  let selector := fun name => do
    let w ← x.read? name 8
    guard (w.toNat < 65536)
    return w.extractLsb' 0 16
  let _ ← selector "cs"
  let _ ← selector "ss"
  return ⟨General.ptrace.core x, ← x.read? "fs_base" 8, ← x.read? "gs_base" 8,
    ← selector "ds", ← selector "es", ← selector "fs", ← selector "gs"⟩

def frameContext? (x : Image rtSigframe) : Option (Image sigcontext) := do
  let uc ← x.nested? "uc" ucontext
  uc.nested? "uc_mcontext" sigcontext

def coreRegs? (x : Image prstatus) : Option (Image userRegs) := x.nested? "pr_reg" userRegs

end Silmaril.Machine.ArchFragment.X86.StateImage.Linux
