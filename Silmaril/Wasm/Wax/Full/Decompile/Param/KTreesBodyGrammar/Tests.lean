module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBody.Tests

/-! # Checks: a `KTree`'s resolved body is in the Core grammar fragment

The tree is `KTreesBody`'s `x_0 + f_0(x_1, 7)`. `KTree.frag_bcode` gives its `Frag` membership,
and `CoreGrammar`'s shared obligations give the other per-body premises from it. -/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammarTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyTests

/-- The grammar fact on `c`'s explicit body, by evaluation, agrees with the general theorem. -/
example : Binary.CoreGrammar.Frag.list
    [.localGet 0, .localGet 1, .const (kIntConst .i32 7), .call 0, .binOp (tnum .i32 .add)] =
      true := by decide

/-- The remaining per-body premises on `c`, through the shared obligations. -/
example : (Binary.hasHints c.bcode = false ∧ Target.attachHints [] c.bcode = .ok c.bcode) ∧
    Silmaril.Wasm.Binary.Core.Expr.dataIdxs c.code = [] :=
  ⟨Binary.CoreGrammar.Frag.hintFree c.frag_bcode,
    Binary.CoreGrammar.Frag.dataIdxs c.frag_bcode toCore_c⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammarTests
