module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstIntWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerI64Out.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstIntWat

/-! # Production `.plain` WAT of the integer-constant module, both widths

**The native printer** (`renderModule_constIntLowered`). For every `t` and `b : BitVec t.width`,
Wax's production printer `Wat.renderModule .plain` returns exactly `constWatText t b` on the
lowered integer-constant module. That module is `constLowered (intSpelling b)` for `i32` and
`constI64Lowered (intSpelling b)` for `i64` (`constLowered_eq_constIntLowered`,
`constI64Lowered_eq_constIntLowered`). The text is the zero-parameter header, then one body line
at depth 1, then `)`:
```
(type $t_0 (func (result T)))
(func $f_0 (export "run") (type $t_0) (result T)
  T.const <intSpelling b>
)
```
`flatBodyText_const` gives the body line from the flat word layout.

**Production `compileWat`** on the decompiler's rendered source, for every bit pattern:
* `compileWat_render_constI64`: the rendered `constModuleAst .i64 (intLit .i64 b)`;
* `compileWat_constText`: the `i32` source text `constText b`.

Each returns exactly `constWatText`. There is no premise: the parse, the lowering and #9248's
elaboration are all discharged.

**Not claimed here:** a read-back of that text (`CoreWat.textCore`), which is separate work, and
any byte statement.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target

theorem constI64Lowered_eq_constIntLowered (b : BitVec 64) :
    constI64Lowered (Decompile.Literal.intSpelling b) = constIntLowered .i64 b := rfl

theorem constLowered_eq_constIntLowered (b : BitVec 32) :
    constLowered (Decompile.Literal.intSpelling b) = constIntLowered .i32 b := rfl

/-- **Wax's native printer** on the lowered integer-constant module. -/
theorem renderModule_constIntLowered (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Wat.renderModule .plain (constIntLowered t b) = .ok (constWatText t b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntWat.renderModule t b

/-- The body line, from the flat word layout. -/
theorem flatBodyText_const (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    flatBodyText [.const (tconst t b)] =
      "  " ++ flatText (straightWords (.const (tconst t b))) ++ "\n" :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntWat.flatBodyText_const t b

/-- **Production `compileWat`, `i64`**, on the decompiler's rendered source. -/
theorem compileWat_render_constI64 (b : BitVec 64) :
    ∃ s, Render.render (constModuleAst .i64 (Decompile.Convert.intLit .i64 b)) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (constWatText .i64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntWat.compileWat_render_constI64 b

/-- **Production `compileWat`, `i32`**, on the source text `constText b`. -/
theorem compileWat_constText (b : BitVec 32) :
    Pipeline.compileWat {} .plain (constText b).toUTF8 = .ok (constWatText .i32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntWat.compileWat_constText b

end Silmaril.Wasm.Wax.Full.Decompile.Param
