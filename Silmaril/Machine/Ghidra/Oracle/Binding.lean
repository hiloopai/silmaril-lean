module

public import Silmaril.Machine.Ghidra.Oracle.Types

@[expose] public section

namespace Silmaril.Machine.Ghidra.Oracle

/-- Independent review pin. Neither generator writes this file.
Each line is one complete instruction, including unreachable padding. -/
def lengthBytes : List UInt8 := [
  0x48, 0xc1, 0xef, 0x07,
  0xb8, 0x01, 0x00, 0x00, 0x00,
  0x74, 0x15,
  0x0f, 0x1f, 0x44, 0x00, 0x00,
  0x83, 0xc0, 0x01,
  0x48, 0xc1, 0xef, 0x07,
  0x75, 0xf7,
  0xc3,
  0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
  0xc3]

/-- The *actual* consecutive fetch and complete projected row. A RET
comparison includes equality of continuations for every stack value. -/
def Matches (bytes : List UInt8) (table : Registers → Option Row)
    (s : Registers) (fetch : List UInt8) (choices : Nat) (effect : Effect) : Prop :=
  (bytes.drop s.pc).take fetch.length = fetch ∧
  table s = some ⟨fetch.length, choices, effect⟩

/-- Domain of the extracted rows, before checking machine word widths. -/
def Supported (s : Registers) : Prop :=
  s.sp = 8 ∧ (s.pc ∈ [0, 4, 9, 19, 23, 25, 32] ∨
    (s.pc = 11 ∨ s.pc = 26) ∧ s.ax = 1 ∨ s.pc = 16 ∧ 1 ≤ s.ax ∧ s.ax ≤ 9)

/-- Kernel proof obligations for a proposed byte image and table. These
pin a particular oracle artifact. They do not define x86 instructions. -/
structure Certificate (bytes : List UInt8) (table : Registers → Option Row) : Prop where
  imageEq : bytes = lengthBytes
  outside : ∀ s, ¬ Supported s → table s = none
  shift0 : ∀ d a z, Matches bytes table ⟨0, 8, d, a, z⟩ [0x48, 0xc1, 0xef, 7] 2
    (.next ⟨4, 8, d / 128, a, d / 128 == 0⟩)
  move4 : ∀ d a z, Matches bytes table ⟨4, 8, d, a, z⟩ [0xb8, 1, 0, 0, 0] 0
    (.next ⟨9, 8, d, 1, z⟩)
  taken9 : ∀ d a, Matches bytes table ⟨9, 8, d, a, true⟩ [0x74, 0x15] 0
    (.next ⟨32, 8, d, a, true⟩)
  fall9 : ∀ d a, Matches bytes table ⟨9, 8, d, a, false⟩ [0x74] 0
    (.next ⟨11, 8, d, a, false⟩)
  nop11 : ∀ d z, Matches bytes table ⟨11, 8, d, 1, z⟩ [0x0f, 0x1f, 0x44, 0, 0] 0
    (.next ⟨16, 8, d, 1, z⟩)
  add16 : ∀ d a z, 1 ≤ a → a ≤ 9 → Matches bytes table ⟨16, 8, d, a, z⟩ [0x83, 0xc0, 1] 0
    (.next ⟨19, 8, d, a + 1, false⟩)
  shift19 : ∀ d a z, Matches bytes table ⟨19, 8, d, a, z⟩ [0x48, 0xc1, 0xef, 7] 2
    (.next ⟨23, 8, d / 128, a, d / 128 == 0⟩)
  taken23 : ∀ d a, Matches bytes table ⟨23, 8, d, a, false⟩ [0x75, 0xf7] 0
    (.next ⟨16, 8, d, a, false⟩)
  fall23 : ∀ d a, Matches bytes table ⟨23, 8, d, a, true⟩ [0x75] 0
    (.next ⟨25, 8, d, a, true⟩)
  ret25 : ∀ d a z, Matches bytes table ⟨25, 8, d, a, z⟩ [0xc3] 0
    (.ret [8, 9, 10, 11, 12, 13, 14, 15] (fun t => ⟨t, 16, d, a, z⟩))
  nop26 : ∀ d z, Matches bytes table ⟨26, 8, d, 1, z⟩ [0x66, 0x0f, 0x1f, 0x44, 0, 0] 0
    (.next ⟨32, 8, d, 1, z⟩)
  ret32 : ∀ d a z, Matches bytes table ⟨32, 8, d, a, z⟩ [0xc3] 0
    (.ret [8, 9, 10, 11, 12, 13, 14, 15] (fun t => ⟨t, 16, d, a, z⟩))

end Silmaril.Machine.Ghidra.Oracle
