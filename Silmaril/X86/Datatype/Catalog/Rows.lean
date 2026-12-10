module

public import Silmaril.X86.Datatype.Catalog.Codec

/-! # Sandpile datatype diagrams in source order

See the [inventory](../../../../docs/projects/systems/compositional-isa/x86-datatype.md)
for the source revision, interpretation choices and per-row references.
-/

@[expose] public section

namespace Silmaril.X86.Datatype

/-- Source headings. These are neither register names nor feature tests. -/
inductive Group where
  | integer | fp | mmx | sse | sse2 | f16c | avx | mvex | evex
  deriving DecidableEq, Repr

def Group.all : List Group := [.integer, .fp, .mmx, .sse, .sse2, .f16c, .avx, .mvex, .evex]

namespace Layout

def sint (w : WordSize) : Layout := ⟨.integer w (some .signed), 1, false⟩
def uint (w : WordSize) : Layout := ⟨.integer w (some .unsigned), 1, false⟩
def ints (w : WordSize) (n : Nat) : Layout := ⟨.integer w none, n, false⟩
def full (a : Scalar) (n : Nat) : Layout := ⟨a, n, false⟩
def low (a : Scalar) (n : Nat) : Layout := ⟨a, n, true⟩

end Layout

open Layout in
def Group.table : Group → List Layout
  | .integer =>
    [sint .byte, sint .word, sint .dword, sint .qword,
     uint .byte, uint .word, uint .dword, uint .qword,
     full (.decimal .unpacked) 1, full (.decimal .pair) 1]
  | .fp =>
    [full .half 1, full .single 1, full .double 1, full .extended 1,
     sint .word, sint .dword, sint .qword, full (.decimal .x87) 1]
  | .mmx =>
    [ints .byte 8, ints .word 4, ints .dword 2, ints .qword 1,
     ints .byte 16, ints .word 8, ints .dword 4, ints .qword 2]
  | .sse => [low .single 4, full .single 4]
  | .sse2 => [low .double 2, full .double 2]
  | .f16c => [full .half 4, full .half 8]
  | .avx =>
    [ints .byte 32, ints .word 16, ints .dword 8, ints .qword 4,
     low .single 8, low .double 4, full .single 8, full .double 4]
  | .mvex =>
    [ints .dword 16, ints .qword 8, low .single 16, low .double 8,
     full .single 16, full .double 8]
  | .evex =>
    [ints .byte 64, ints .word 32, ints .dword 16, ints .qword 8,
     low .half 32, low .single 16, low .double 8,
     full .half 32, full .single 16, full .double 8]

/-- Identity survives overlapping layouts. The index is zero-based. -/
structure Row where
  group : Group
  index : Fin group.table.length
  deriving DecidableEq, Repr

def Row.layout (r : Row) : Layout := r.group.table[r.index.val]

/-- Checked lookup by one-based diagram number within a heading. -/
def Group.row? (g : Group) : Nat → Option Row
  | 0 => none
  | i + 1 => if h : i < g.table.length then some ⟨g, ⟨i, h⟩⟩ else none

def Row.all : List Row :=
  Group.all.flatMap (fun g => (List.finRange g.table.length).map (Row.mk g))

end Silmaril.X86.Datatype
