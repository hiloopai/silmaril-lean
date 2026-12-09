module

public import Silmaril.X86.FramedLeaf.Thms
public import Silmaril.X86.PureLeaf.Thms

/-! # Standard-frame certificates for SQLite 3.54.1 build queries at `-O0`

The bytes and link-time addresses are those of `sqlite3_threadsafe` and
`sqlite3_libversion_number` in the default x86-64 `-O0` unstripped
`libsqlite3.so` variant, as pinned by `defaultO0Threadsafe` and
`defaultO0Version` in `Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence`.
Both are `push rbp; mov rbp, rsp; mov eax, imm32; pop rbp; ret`. The
register-only checker rejects them, and the standard-frame checker accepts them.
-/

@[expose] public section

namespace Silmaril.X86.FramedLeaf.Tests

open Silmaril.X86.PureLeaf (FunctionObject RegisterOp evalRegisterOps)

/-- `sqlite3_threadsafe`, SQLite 3.54.1 default x86-64 `-O0`. -/
def threadsafeO0 : FunctionObject :=
  ⟨⟨958636, [0x55, 0x48, 0x89, 0xe5, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x5d, 0xc3]⟩, 0, .sysv64, []⟩

/-- `sqlite3_libversion_number`, SQLite 3.54.1 default x86-64 `-O0`. -/
def versionO0 : FunctionObject :=
  ⟨⟨958625, [0x55, 0x48, 0x89, 0xe5, 0xb8, 0xb1, 0x99, 0x2e, 0x00, 0x5d, 0xc3]⟩, 0, .sysv64, []⟩

theorem threadsafeO0_check : check threadsafeO0 [.move32 .eax 1] = true := by decide

theorem versionO0_check : check versionO0 [.move32 .eax 3054001] = true := by decide

/-- The register-only checker rejects the frame. -/
example : PureLeaf.checkRegisters threadsafeO0 [.move32 .eax 1] = false := by decide

/-- A frame-free body is not a standard frame. -/
example : check ⟨⟨0, [0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]⟩, 0, .sysv64, []⟩
    [.move32 .eax 1] = false := by decide

/-- A wrong immediate is rejected. -/
example : check threadsafeO0 [.move32 .eax 0] = false := by decide

private theorem move32_eax (v : BitVec 32) (s : State) :
    ((evalRegisterOps [.move32 .eax v] (enter s)).read .rax).setWidth 32 = v := by
  simp [evalRegisterOps, RegisterOp.eval, PureLeaf.WriteReg32.reg]

/-- Every call returns 1 in EAX, restores RBP and writes only the frame slot. -/
theorem threadsafeO0_result : ResultCorrect threadsafeO0 (fun _ => 1) :=
  Correct.result (check_sound threadsafeO0_check) (move32_eax 1)

/-- Every call returns 3054001 (`SQLITE_VERSION_NUMBER`) in EAX, restores RBP and
writes only the frame slot. -/
theorem versionO0_result : ResultCorrect versionO0 (fun _ => 3054001) :=
  Correct.result (check_sound versionO0_check) (move32_eax 3054001)

end Silmaril.X86.FramedLeaf.Tests
