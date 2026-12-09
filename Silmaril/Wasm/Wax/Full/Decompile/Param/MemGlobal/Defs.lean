module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal

/-- Symbolic memory names need not be canonical: this profile has no memory references. -/
abbrev Row := Option String × Wasm.MemoryType

def memory (r : Row) : Target.Text.ModuleField :=
  .memory r.1 (Bridge.toTargetMem r.2) none []

/-- The symbolic module at the lowering/resolution boundary. -/
def lowered (rs : List Row) (g : Option String) (b : BitVec 32) (n : String) : Target.Text.Module :=
  { fields := rs.map memory ++
    [.global g ⟨false, .i32⟩ [.const (.i32 (Literal.intSpelling b))] [n]] }

/-- Resolved sections, excluding name metadata and encoding choices. -/
def payload (rs : List Row) (b : BitVec 32) (n : String) : Target.Module :=
  { memories := rs.map fun r => Bridge.toTargetMem r.2
    globals := [⟨⟨false, .i32⟩, [.const (.i32 ⟨b⟩)]⟩]
    exports := [⟨n, .global, 0⟩] }

def core (rs : List Row) (b : BitVec 32) (n : String) : Wasm.Module :=
  { memories := rs.map Prod.snd
    globals := [⟨⟨.const, .num (.int .i32)⟩, [.intConst .i32 b]⟩]
    exports := [⟨n, .global ⟨⟨0, by decide⟩⟩⟩] }

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal
