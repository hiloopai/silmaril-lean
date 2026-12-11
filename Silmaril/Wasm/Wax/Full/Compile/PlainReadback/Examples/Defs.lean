module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.PlainReadback.Examples

/-- A named module with an immutable global and an inline export. The function
has no explicit type index. Both backends must intern its signature. -/
def demo : Target.Text.Module :=
  { name := some "demo"
    fields := [
      .global (some "g") ⟨false, .i32⟩ [.const (.i32 "40")] [],
      .func (some "run") (none, some ⟨#[], #[.i32]⟩) []
        [.globalGet (.id "g"), .const (.i32 "2"), .binOp (.i32 .add)] ["run"] none] }

def demoCore : Wasm.Module :=
  { types := [Text.Core.funcRec ⟨[], [.num (.int .i32)]⟩]
    globals := [⟨⟨.const, .num (.int .i32)⟩, [.intConst .i32 40]⟩]
    funcs := [⟨⟨0⟩, [], [.globalGet ⟨0⟩, .intConst .i32 2, .intBinOp .i32 .add]⟩]
    exports := [⟨"run", .func ⟨0⟩⟩] }

end Silmaril.Wasm.Wax.Full.PlainReadback.Examples
