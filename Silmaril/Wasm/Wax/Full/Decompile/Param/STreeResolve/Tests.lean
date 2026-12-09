module

import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeResolve.Thms
import Silmaril.Wasm.Wax.Full.Pipeline.Defs

/-! # Resolution of structured bodies: a nested representative

The body is `if x_0 { do i32 { if x_1 { x_0 } else { x_0.rotl(x_1) } } } else { x_1 }`. It has
a nested `if` inside a block inside an `if` branch, and a rotation. The closure lemmas build its
invariant and Core code; at the pipeline's options it resolves to `oneFuncOut` of its binary
body, which projects to the expected Core module. The same tree as an `STree` gives exactly that
body, binary body and Core code, through the model instance. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeResolveTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

abbrev x (k : Fin 2) : List Target.TInstr := [.localGet (.id (Convert.localName k.val))]
abbrev bx (k : Fin 2) : List Target.BInstr := [.localGet k.val]
abbrev cx (k : Fin 2) : List Silmaril.Wasm.Instr := [.localGet ⟨Convert.idx k.val⟩]

/-- The lowered body. -/
abbrev body : List Target.TInstr :=
  x 0 ++ [valIf .i32 [valBlock .i32 (x 1 ++ [valIf .i32 (x 0)
    (x 0 ++ x 1 ++ [.binOp (tnum .i32 .rotl)])])] (x 1)]

/-- The resolved body. -/
abbrev bbody : List Target.BInstr :=
  bx 0 ++ [.if () (some (.valType .i32)) [.block () (some (.valType .i32)) (bx 1 ++
    [.if () (some (.valType .i32)) (bx 0) (bx 0 ++ bx 1 ++ [.binOp (tnum .i32 .rotl)])])] (bx 1)]

/-- The Core code. -/
abbrev code : List Silmaril.Wasm.Instr :=
  cx 0 ++ [.if_ (.value (.num (.int .i32))) [.block (.value (.num (.int .i32))) (cx 1 ++
    [.if_ (.value (.num (.int .i32))) (cx 0) (cx 0 ++ cx 1 ++ [.intBinOp .i32 .rotl])])] (cx 1)]

theorem hbody : ResolvesBody body bbody :=
  .append (.localGet 0) (.ifElse (.block (.append (.localGet 1)
    (.ifElse (.localGet 0) (.append (.append (.localGet 0) (.localGet 1)) (.binOp .rotl)))))
    (.localGet 1))

theorem hcode : Bridge.toCoreInstrs bbody = .ok code :=
  toCore_app (toCore_localGet 0) (toCore_if (toCore_block (toCore_app (toCore_localGet 1)
    (toCore_if (toCore_localGet 0) (toCore_app (toCore_app (toCore_localGet 0)
      (toCore_localGet 1)) (toCore_binOp .rotl))))) (toCore_localGet 1))

example : Resolve.module_ (Pipeline.resolveOptions {}) (oneFuncLowered .i32 body) =
    .ok (oneFuncOut bbody) :=
  resolve_oneFunc _ hbody

example : Bridge.toCoreModule (oneFuncPayload bbody) = .ok (treeMod .i32 code, {}) :=
  toCoreModule_oneFunc hcode

example : resolveToCore (oneFuncLowered .i32 body) = .ok (treeMod .i32 code) :=
  resolveToCore_oneFunc hbody hcode

/-! ## The nested `STree` model -/

open Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter in
/-- The same shape as a `STree`: `if x_0 { do i32 { if x_1 { x_0 } else { x_0.rotl(x_1) } } }
else { x_1 }`. Its lowered body is `body`, its binary body `bbody`, and its Core code `code`. -/
example :
    let e : STree := .ite (.local 0) (.blk (.ite (.local 1) (.local 0) (.bin .rotl (.local 0)
      (.local 1)))) (.local 1)
    stTcode e = body ∧ stBcode e = bbody ∧ stCode e = code ∧
      Resolve.module_ (Pipeline.resolveOptions {}) (oneFuncLowered .i32 (stTcode e)) =
        .ok (stOut e) ∧
      resolveToCore (oneFuncLowered .i32 (stTcode e)) = .ok (treeMod .i32 (stCode e)) :=
  ⟨rfl, rfl, rfl, resolve_stLowered _ _, resolveToCore_stLowered _⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeResolveTests
