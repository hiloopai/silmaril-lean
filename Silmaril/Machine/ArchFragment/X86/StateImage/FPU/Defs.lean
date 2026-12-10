module

public import Silmaril.Machine.ArchFragment.X86.StateImage.Defs
public import Silmaril.Machine.ArchFragment.X87State.Defs

/-! # Protected-mode legacy x87, long-mode FX and Linux v6.12 FP objects -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage.FPU

inductive Operand where
  | w16 | w32
  deriving DecidableEq

def Operand.stride : Operand → Nat
  | .w16 => 2
  | .w32 => 4

/-- FLDENV / F[N]STENV. The 16-bit protected-mode form has no opcode. -/
def env : Operand → Layout
  | .w16 => ⟨1, fields 2 ["cwd", "swd", "twd", "fip", "fcs", "fdp", "fds"]⟩
  | .w32 => ⟨1,
    (["cwd", "swd", "twd"].flatMap fun n =>
      [⟨n, 2, .value⟩, ⟨n ++ "_high", 2, .reserved⟩]) ++
    fields 4 ["fip"] ++ fields 2 ["fcs", "fop"] ++ fields 4 ["fdp"] ++
    fields 2 ["fds"] ++ [⟨"fds_high", 2, .reserved⟩]⟩

def fsave (o : Operand) : Layout := ⟨1, (env o).fields ++ fields 80 ["st_space"]⟩

/-- Linux adds a software word beyond the 108 hardware bytes. -/
def fregs : Layout :=
  ⟨4, fields 4 ["cwd", "swd", "twd", "fip", "fcs", "foo", "fos"] ++
    fields 80 ["st_space"] ++ [⟨"status", 4, .software⟩]⟩

inductive Pointers where
  | selectors | flat64
  deriving DecidableEq

def pointerFields : Pointers → List Field
  | .flat64 => fields 8 ["rip", "rdp"]
  | .selectors =>
    fields 4 ["fip"] ++ fields 2 ["fcs"] ++ [⟨"ip_high", 2, .reserved⟩] ++
    fields 4 ["fdp"] ++ fields 2 ["fds"] ++ [⟨"dp_high", 2, .reserved⟩]

def simdFields : List Field :=
  fields 4 ["mxcsr", "mxcsr_mask"] ++ fields 128 ["st_space"] ++ fields 256 ["xmm_space"]

/-- Native 64-bit mode with sixteen XMM slots. REX.W selects flat64. -/
def fx (p : Pointers) : Layout := ⟨16,
  fields 2 ["cwd", "swd"] ++ fields 1 ["ftw"] ++ [⟨"ftw_high", 1, .reserved⟩] ++
  fields 2 ["fop"] ++ pointerFields p ++ simdFields ++
  [⟨"reserved", 48, .reserved⟩, ⟨"sw_reserved", 48, .software⟩]⟩

def fxSlot : Layout := ⟨1, [⟨"st", 10, .value⟩, ⟨"high", 6, .reserved⟩]⟩

def linuxPrefix : List Field :=
  fields 2 ["cwd", "swd", "twd", "fop"] ++ pointerFields .flat64 ++ simdFields

def fxregs : Layout := ⟨16, linuxPrefix ++
  [⟨"padding", 48, .reserved⟩, ⟨"sw_reserved", 48, .software⟩]⟩

def userI387 : Layout := ⟨8, linuxPrefix ++ [⟨"padding", 96, .padding⟩]⟩

def fpstate64 : Layout := ⟨8, linuxPrefix ++
  [⟨"reserved2", 48, .reserved⟩, ⟨"sw_reserved", 48, .software⟩]⟩

/-- TOP indexes physical registers. Saved data slots count from ST(0). -/
def top (sw : BitVec 16) : Fin 8 := (sw.extractLsb' 11 3).toFin

def physical (sw : BitVec 16) (i : Fin 8) : Fin 8 := top sw + i

def logical (sw : BitVec 16) (r : Fin 8) : Fin 8 := r - top sw

end Silmaril.Machine.ArchFragment.X86.StateImage.FPU
