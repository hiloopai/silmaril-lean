module

public import Silmaril.Machine.ArchFragment.X86.StateImage.Linux.Defs

/-! # Linux v6.12 task-local storage, LP64 GCC layout
Pointer fields are uninterpreted. All sizes are bytes. -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage.Kernel

def inactive : Layout := ⟨8, fields 8 ["r15", "r14", "r13", "r12", "bx", "bp", "ret_addr"]⟩

def forkFrame : Layout :=
  ⟨8, fields inactive.size ["frame"] ++ fields Linux.ptRegs.size ["regs"]⟩

def fredInfo : Layout := ⟨8, fields 8 ["edata"] ++ [⟨"resv", 8, .reserved⟩]⟩

def fredFrame : Layout :=
  ⟨8, fields Linux.ptRegs.size ["regs"] ++ fields fredInfo.size ["info"]⟩

def shstk : Layout := ⟨8, fields 8 ["base", "size"]⟩

def ioBitmap : Layout := ⟨8,
  fields 8 ["sequence"] ++ fields 4 ["refcnt", "max"] ++ fields Linux.ioPerm.size ["bitmap"]⟩

/-- Packed GDT descriptor. The last two units contain GCC bitfields. -/
def descriptor : Layout := ⟨1, fields 2 ["limit0", "base0", "_access", "_flags"]⟩

/-- Native modify_ldt UAPI. Bits 8–31 of the flags word are padding. -/
def userDesc : Layout := ⟨4, fields 4 ["entry_number", "base_addr", "limit", "_flags"]⟩

def permission : Layout :=
  ⟨8, fields 8 ["__state_perm"] ++ fields 4 ["__state_size", "__user_state_size"]⟩

def fpuConfig : Layout := ⟨8, fields 4 ["max_size", "default_size"] ++
  fields 8 ["max_features", "default_features", "legacy_features", "independent_features"]⟩

/-- 4096 models the C union's static sizeof. Other extents describe captured
storage beginning at regs, with no assertion that sizeof changes. -/
def fpstate (extent : Nat) : Layout := ⟨64,
  fields 4 ["size", "user_size"] ++ fields 8 ["xfeatures", "user_xfeatures", "xfd"] ++
  fields 1 ["_flags"] ++ [⟨"_gap", 31, .padding⟩] ++ fields extent ["regs"]⟩

def fpu (extent : Nat) : Layout := ⟨64,
  fields 4 ["last_cpu"] ++ [⟨"_gap", 4, .padding⟩] ++
  fields 8 ["avx512_timestamp", "fpstate", "__task_fpstate"] ++
  fields permission.size ["perm", "guest_perm"] ++ fields (fpstate extent).size ["__fpstate"]⟩

inductive Shadow where
  | disabled | enabled
  deriving DecidableEq

def shadowFields : Shadow → List Field
  | .disabled => [⟨"_gap", 40, .padding⟩]
  | .enabled => fields 8 ["features", "features_locked"] ++ fields shstk.size ["shstk"] ++
      [⟨"_gap", 8, .padding⟩]

def thread (shadow : Shadow) (extent : Nat) : Layout := ⟨64,
  fields (3 * descriptor.size) ["tls_array"] ++ fields 8 ["sp"] ++
  fields 2 ["es", "ds", "fsindex", "gsindex"] ++ fields 8 ["fsbase", "gsbase"] ++
  fields 32 ["ptrace_bps"] ++ fields 8 ["virtual_dr6", "ptrace_dr7", "cr2", "trap_nr",
    "error_code", "io_bitmap", "iopl_emul"] ++
  fields 1 ["_warn"] ++ [⟨"_pad", 3, .padding⟩] ++ fields 4 ["pkru"] ++
  shadowFields shadow ++ fields (fpu extent).size ["fpu"]⟩

end Silmaril.Machine.ArchFragment.X86.StateImage.Kernel
