module

public import Silmaril.Machine.ArchFragment.X86.StateImage.Defs

/-! # Linux v6.12 native x86-64 LP64
Names follow the kernel declarations. Prefix sums include C padding. -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage.Linux

def entryPrefix : List Field := fields 8
  ["r15", "r14", "r13", "r12", "bp", "bx", "r11", "r10", "r9", "r8",
   "ax", "cx", "dx", "si", "di", "orig_ax", "ip"]

/-- Kernel-internal C object. Both selector unions retain the entire extended slot. -/
def ptRegs : Layout :=
  ⟨8, entryPrefix ++ fields 8 ["csx", "flags", "sp", "ssx"]⟩

/-- Ptrace general registers and the nested ELF gregset. -/
def userRegs : Layout :=
  ⟨8, entryPrefix ++ fields 8
    ["cs", "flags", "sp", "ss", "fs_base", "gs_base", "ds", "es", "fs", "gs"]⟩

def sigcontext : Layout := ⟨8,
  fields 8 ["r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
    "di", "si", "bp", "bx", "dx", "ax", "cx", "sp", "ip", "flags"] ++
  fields 2 ["cs", "gs", "fs", "ss"] ++ fields 8 ["err", "trapno", "oldmask", "cr2", "fpstate"] ++
  [⟨"reserved1", 64, .reserved⟩]⟩

def altStack : Layout := ⟨8,
  fields 8 ["ss_sp"] ++ fields 4 ["ss_flags"] ++ [⟨"_gap", 4, .padding⟩] ++ fields 8 ["ss_size"]⟩

def ucontext : Layout := ⟨8,
  fields 8 ["uc_flags", "uc_link"] ++ fields altStack.size ["uc_stack"] ++
  fields sigcontext.size ["uc_mcontext"] ++ fields 8 ["uc_sigmask"]⟩

/-- Fixed part only. fpstate is a pointer and siginfo is an opaque union. -/
def rtSigframe : Layout :=
  ⟨8, fields 8 ["pretcode"] ++ fields ucontext.size ["uc"] ++ fields 128 ["info"]⟩

def statusCommon : Layout := ⟨8,
  fields 12 ["pr_info"] ++ fields 2 ["pr_cursig"] ++ [⟨"_gap", 2, .padding⟩] ++
  fields 8 ["pr_sigpend", "pr_sighold"] ++ fields 4 ["pr_pid", "pr_ppid", "pr_pgrp", "pr_sid"] ++
  fields 16 ["pr_utime", "pr_stime", "pr_cutime", "pr_cstime"]⟩

/-- ELF descriptor only. The enclosing note uses four-byte file alignment. -/
def prstatus : Layout := ⟨8, fields statusCommon.size ["common"] ++
  fields userRegs.size ["pr_reg"] ++ fields 4 ["pr_fpvalid"] ++ [⟨"_tail", 4, .padding⟩]⟩

/-- PTRACE_PEEKUSER address space, including legacy fields. -/
def user : Layout := ⟨8, fields userRegs.size ["regs"] ++ fields 4 ["u_fpvalid"] ++
  [⟨"pad0", 4, .padding⟩] ++ fields 512 ["i387"] ++
  fields 8 ["u_tsize", "u_dsize", "u_ssize", "start_code", "start_stack", "signal"] ++
  [⟨"reserved", 4, .reserved⟩, ⟨"pad1", 4, .padding⟩] ++
  fields 8 ["u_ar0", "u_fpstate", "magic"] ++ fields 32 ["u_comm"] ++
  fields 64 ["u_debugreg"] ++ fields 8 ["error_code", "fault_address"]⟩

def shadowStack : Layout := ⟨8, fields 8 ["ssp"]⟩
def ioPerm : Layout := ⟨8, fields 8192 ["bitmap"]⟩

end Silmaril.Machine.ArchFragment.X86.StateImage.Linux
