module

public import Silmaril.Machine.FieldSelection.DAG.Defs
public import Silmaril.Machine.FieldSelection.RTL.Defs

/-! Normalized plans for the original C example in the SSA guide.
Register numbers illustrate one Clang 19 and GCC 14 x86-64 compilation. -/

@[expose] public section
namespace Silmaril.Machine.FieldSelection.Example

def llvm : DAG.Plan where
  seed := ⟨[.constant ⟨7⟩, .copyToReg 0 1 3], 2, none⟩
  test64 := 2
  load := ⟨2, 8, 0, DAG.ordered⟩
  fromNull := 3
  fromLive := 0
  result := 1

def gcc : RTL.Plan where
  testDI := 99
  ifNull := ⟨98, .atom (.imm ⟨7⟩)⟩
  ifLive := ⟨99, 8, 98⟩
  join := ⟨0, .atom (.reg 98)⟩

def llvmRecipe : DAG.Recipe := ⟨⟨2, 8, ⟨7⟩⟩, 3, 0, 1⟩
def gccRecipe : RTL.Recipe := ⟨⟨99, 8, ⟨7⟩⟩, 98, 0⟩

end Silmaril.Machine.FieldSelection.Example
