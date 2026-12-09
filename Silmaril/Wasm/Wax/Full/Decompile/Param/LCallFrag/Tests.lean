module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallFrag.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolve.Tests

/-! # Checks: an `LCall` function's resolved body is in the Core grammar fragment

The function is `LCallResolve`'s `f`: `x_2 := x_0 + f_0(x_1, 7); return x_2 + x_0`, with one
declared local, a write and a call. `frag_lcBcode` gives its `Frag` membership, and
`CoreGrammar`'s shared obligations give the other per-body premises from it. -/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallFragTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolveTests

/-- The grammar fact on `f`'s explicit body, by evaluation, agrees with the general theorem. -/
example : Binary.CoreGrammar.Frag.list
    [.localGet 0, .localGet 1, .const (lcConst .i32 7), .call 0, .binOp (tnum .i32 .add),
      .localSet 2, .localGet 2, .localGet 0, .binOp (tnum .i32 .add)] = true := by decide

example : Binary.CoreGrammar.Frag.list (lcBcode f) = true := frag_lcBcode f

/-- The remaining per-body premises on `f`, through the shared obligations. -/
example : (Binary.hasHints (lcBcode f) = false ∧
      Target.attachHints [] (lcBcode f) = .ok (lcBcode f)) ∧
    Silmaril.Wasm.Binary.Core.Expr.dataIdxs (lcCode f) = [] :=
  ⟨Binary.CoreGrammar.Frag.hintFree (frag_lcBcode f),
    Binary.CoreGrammar.Frag.dataIdxs (frag_lcBcode f) toCore_f⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallFragTests
