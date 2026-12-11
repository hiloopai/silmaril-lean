module

/-! Single-stage IA-32e paging geometry and semantic entries. Levels count
from zero at the PT. The word operations below do not test canonicality. -/

@[expose] public section

namespace Silmaril.Machine.X86.Paging

inductive Mode where
  | four | five
  deriving DecidableEq, Repr

def Mode.top : Mode → Nat
  | .four => 3
  | .five => 4

def Mode.width (m : Mode) : Nat := 12 + 9 * (m.top + 1)

/-- PT, PD, PDPT, PML4 and (only in five-level mode) PML5. -/
abbrev Level (m : Mode) := Fin (m.top + 1)

abbrev Index := Fin 512

def span (level : Nat) : Nat := 2 ^ (12 + 9 * level)

def digit (word : BitVec 64) (level : Nat) : Index :=
  ⟨word.toNat / span level % 512, Nat.mod_lt _ (by decide)⟩

def indices (m : Mode) (word : BitVec 64) (level : Level m) : Index :=
  digit word level.val

/-- Assemble the low payload from the PT offset and the first n digits. -/
def assemble (ds : Nat → Index) (offset : Fin 4096) : Nat → Nat
  | 0 => offset.val
  | n + 1 => (ds n).val * span n + assemble ds offset n

def offset4K (word : BitVec 64) : Fin 4096 :=
  ⟨word.toNat % 4096, Nat.mod_lt _ (by decide)⟩

inductive Size where
  | k4 | m2 | g1
  deriving DecidableEq, Repr

def Size.level : Size → Nat
  | .k4 => 0
  | .m2 => 1
  | .g1 => 2

def Size.bytes (s : Size) : Nat := span s.level

/-- PAT is assumed available. Two-MiB pages do not depend on CR4.PSE. -/
structure Profile where
  maxPhyAddr : Nat
  minimum : 32 ≤ maxPhyAddr
  maximum : maxPhyAddr ≤ 52
  nxe : Bool
  page1G : Bool
  deriving DecidableEq, Repr

abbrev Physical (p : Profile) := Fin (2 ^ p.maxPhyAddr)

/-- Every byte of the aligned extent fits, including the last one. -/
structure Frame (p : Profile) (s : Size) where
  base : Nat
  aligned : base % s.bytes = 0
  fits : base + s.bytes ≤ 2 ^ p.maxPhyAddr
  deriving DecidableEq, Repr

abbrev Table (p : Profile) := Frame p .k4

variable {p : Profile} {s : Size}

def Frame.ofBase? (p : Profile) (s : Size) (base : Nat) : Option (Frame p s) :=
  if h : base % s.bytes = 0 ∧ base + s.bytes ≤ 2 ^ p.maxPhyAddr then
    some ⟨base, h.1, h.2⟩
  else none

def Frame.atOffset (f : Frame p s) (i : Fin s.bytes) : Physical p :=
  ⟨f.base + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) f.fits⟩

def Frame.translate (f : Frame p s) (word : BitVec 64) : Physical p :=
  f.atOffset ⟨word.toNat % s.bytes, Nat.mod_lt _ (by cases s <;> decide)⟩

def slot (t : Table p) (i : Index) : Physical p :=
  t.atOffset ⟨8 * i.val, by change 8 * i.val < 4096; omega⟩

structure Rights where
  user : Bool
  writable : Bool
  executable : Bool
  deriving DecidableEq, Repr

def Rights.meet (a b : Rights) : Rights :=
  ⟨a.user && b.user, a.writable && b.writable, a.executable && b.executable⟩

/-- PWT and PCD on a link describe access to the next table. -/
structure Flags where
  rights : Rights
  pwt : Bool
  pcd : Bool
  accessed : Bool
  deriving DecidableEq, Repr

structure Attributes where
  pat : Bool
  dirty : Bool
  globalPage : Bool
  key : BitVec 4
  deriving DecidableEq, Repr

structure Page (p : Profile) (level : Nat) where
  size : Size
  atLevel : size.level = level
  frame : Frame p size
  flags : Flags
  attributes : Attributes
  deriving DecidableEq, Repr

/-- A PT cannot point to another table. A PML4 or PML5 cannot map a page. -/
inductive Entry (p : Profile) : Nat → Type where
  | absent {n} : Entry p n
  | page {n} (leaf : Page p n) : Entry p n
  | table {n} (flags : Flags) (next : Table p) : Entry p (n + 1)
  deriving Repr

end Silmaril.Machine.X86.Paging
