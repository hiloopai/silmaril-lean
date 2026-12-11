module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeBytesSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeImage

open Silmaril.Wasm.Wax.Full
open OneFuncWriter STreeWriter

/-- All WAX spellings of the two-parameter `i32` shell with the singleton expression `e`.
Only the comparison erases locations. No size or compilation hypothesis enters here. -/
def Source (src : ByteArray) (e : STree) : Prop :=
  ∃ p, parseBytes src = .ok p ∧ SameUpToLoc p (boundModuleAst .i32 [e.wax])

/-- The code section's content length must fit in an unsigned 32-bit field. -/
def Fits (e : STree) : Prop := (codeContent (stBodyBytes e)).length < 2 ^ 32

/-- The precise Wasm spelling, including the function, local and type names. -/
def wasm (e : STree) : ByteArray := ⟨(frameBytes (stBodyBytes e)).toArray⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeImage
