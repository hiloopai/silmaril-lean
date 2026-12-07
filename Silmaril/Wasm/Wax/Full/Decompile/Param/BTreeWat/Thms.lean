module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatModule.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeWat

/-! # The block subprofile's lowered target, printed by Wax and read back

`btLowered t e` is the explicit lowered module of the block subprofile (`BTreeResolve`). This
header discharges every body premise of `NestWatModule.textCore_renderModule_nest` for its body
`btTcode t e`. So Wax's native printer's text for it reads back through `CoreWat.textCore` as
exactly `bMod t e`.

* **Shape** (`btLowered_eq`, `bMod_eq`). `btLowered t e` is `oneFuncLowered t (btTcode t e)`,
  and `bMod t e` is `treeMod t` of the tree's Core code. Both hold by `rfl`.
* **Layout** (`nestList_bt`). At depth `d`, the body is a `NestList` with tokens `btToks t e`
  when `d + e.blockDepth ≤ 30`. This is the printer's real width condition, through the merged
  flat-line lemmas: a `local.get $x_k` line is flat at depth up to `30`, an operator line up to
  `34`, and a `block (result T)` head up to `30`. It is sufficient, not necessary: a
  `local.get` line would still fit at depth `32`.
* **Pre-layout and hints** (`nestFixed_bt`, `noIndirect_bt`). The body is `NestFixed`, and no
  token is an indirect call.
* **The body read** (`btcursor`, `expr_bt`). Production `Source.exprFuel?` reads
  `btToks t e ++ rest` as the tree's code, then `rest`. This holds in every context whose locals
  are `x_0`, `x_1`, given fuel at least the token count and a `rest` that does not start with an
  identifier. Blocks use #9448's `exprFuel_block` in the context with one unnamed label pushed.
  At `Source.expr?`'s own fuel this is the module theorem's `hx`, with no remaining premise.
* **The read-back** (`textCore_renderModule_btLowered`). If `e.blockDepth ≤ 29`, the module
  renders, and `CoreWat.textCore` reads the text back as `bMod t e`. This holds for every
  `BTree`, rotations included, at both integer types.

`btLowered t e` is the explicit lowering **model**. Nothing here is about production lowering
(`Task.lowerBT`, the located driver), `compileWat`, bytes, validation or semantics.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core

theorem btLowered_eq (t : IntType) (e : BTree) :
    btLowered t e = oneFuncLowered t (btTcode t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeWat.btLowered_eq t e

theorem bMod_eq (t : IntType) (e : BTree) : bMod t e = treeMod t ((e.toE t).code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeWat.bMod_eq t e

/-- **The nested layout** of a tree's body at depth `d`, under the width condition. -/
theorem nestList_bt (t : IntType) (e : BTree) (d : Nat) (hd : d + e.blockDepth ≤ 30) :
    ∃ ls, NestList straightWords d (btTcode t e) ls (btToks t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeWat.nestList_bt t e d hd

theorem nestFixed_bt (t : IntType) (e : BTree) : NestFixed (btTcode t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeWat.nestFixed_bt t e

theorem noIndirect_bt (t : IntType) (e : BTree) : NoIndirect (btToks t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeWat.noIndirect_bt t e

/-- **The body cursor**, with explicit fuel and suffix conditions. -/
theorem btcursor (t : IntType) (e : BTree) (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"])
    (f : Nat) (rest : List SExp) (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hf : (btToks t e).length ≤ f) :
    (Source.exprFuel? f I (btToks t e ++ rest)).map Subtype.val =
      (Source.exprFuel? (f - ((e.toE t).code).length) I rest).map
        fun d => (e.toE t).code ++ d.1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeWat.btcursor t e I h f rest hrest hf

/-- **The body read**: `Source.expr?` reads a tree's tokens as its code. -/
theorem expr_bt (t : IntType) (e : BTree) (J : IdCtx) (h : J.locals = [some "x_0", some "x_1"]) :
    (Source.expr? J (btToks t e)).map Subtype.val = some ((e.toE t).code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeWat.expr_bt t e J h

/-- **Wax's native rendering of `btLowered t e` reads back as `bMod t e`.** -/
theorem textCore_renderModule_btLowered (t : IntType) (e : BTree) (hd : e.blockDepth ≤ 29) :
    ∃ txt, Wat.renderModule .plain (btLowered t e) = .ok txt ∧
      CoreWat.textCore txt = some (bMod t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeWat.textCore_renderModule_btLowered t e hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
