module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeResolve

@[expose] public section

/-! # Resolution and Core projection of structured one-function bodies

These are body-generic statements for R (resolve and Core projection) of the structured `i32`
model with nested value blocks and value `if`s. A tree model supplies the body invariant
`ResolvesBody` and the body's Core code by **one structural induction**, with these closure
lemmas at the nodes. No fuel or premise is involved beyond the invariant.

**Closure of `ResolvesBody`:** `ResolvesBody.nil`, `.append`, `.localGet` (`x_0`, `x_1`), `.binOp`
(every `i32` operator, rotations included), `.block` (an unlabelled value block of type `i32`)
and `.ifElse` (an unlabelled value `if` of type `i32` with both branches).

**The module.** `resolve_oneFunc`: production `Resolve.module_ o (oneFuncLowered .i32 body)`
returns exactly `OneFuncWriter.oneFuncOut bb`, under **any** resolver options, for every body with
`ResolvesBody body bb`. `oneFuncOut` is the merged writer's input (#9563), so the writer theorem
composes with no adapter.

**Core projection.** The closure lemmas `toCore_localGet`, `toCore_binOp`, `toCore_block`,
`toCore_if` and `toCore_app` build the body's Core code. `toCoreModule_oneFunc`: the Bridge then
projects `OneFuncWriter.oneFuncPayload bb` to exactly `treeMod .i32 code`, with the plain layout.
`resolveToCore_oneFunc` composes the two.

**The `STree` instance.** For the shared nested model (`Param/STree/Defs`), with the writer's
binary body `STreeWriter.stBcode` (`Param/STreeWriter/Defs`), one structural induction each gives
`resolves_st` and `core_st`. Hence, for **every** tree, rotations included, with no premise and no
fuel:
* `resolve_stLowered`: `Resolve.module_ o (oneFuncLowered .i32 (stTcode e)) = .ok (stOut e)`;
* `toCoreModule_stPayload`: `Bridge.toCoreModule (oneFuncPayload (stBcode e)) =
  .ok (treeMod .i32 (stCode e), {})`;
* `resolveToCore_stLowered`: the two composed.

**Scope.** These are structural statements about production's resolve and Bridge stages. The
validator, the writer's bytes, lowering and the model's definitions are not here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

namespace ResolvesBody

theorem nil : ResolvesBody [] [] := Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.nil

theorem append {b₁ b₂ : List Target.TInstr} {c₁ c₂ : List Target.BInstr}
    (h₁ : ResolvesBody b₁ c₁) (h₂ : ResolvesBody b₂ c₂) : ResolvesBody (b₁ ++ b₂) (c₁ ++ c₂) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.append h₁ h₂

theorem localGet (k : Fin 2) :
    ResolvesBody [.localGet (.id (Convert.localName k.val))] [.localGet k.val] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.localGet k

theorem binOp (o : Silmaril.Wasm.IntBinOp) :
    ResolvesBody [.binOp (tnum .i32 o)] [.binOp (tnum .i32 o)] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.binOp o

theorem block {b : List Target.TInstr} {c : List Target.BInstr} (h : ResolvesBody b c) :
    ResolvesBody [valBlock .i32 b] [.block () (some (.valType .i32)) c] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.block h

theorem ifElse {th el : List Target.TInstr} {ct ce : List Target.BInstr}
    (ht : ResolvesBody th ct) (he : ResolvesBody el ce) :
    ResolvesBody [valIf .i32 th el] [.if () (some (.valType .i32)) ct ce] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.ifElse ht he

end ResolvesBody

/-- **Production resolution** of the one-function module around a body with the invariant: exactly
the writer's input `oneFuncOut bb`, under any resolver options. -/
theorem resolve_oneFunc (o : Resolve.Options) {body : List Target.TInstr}
    {bb : List Target.BInstr} (h : ResolvesBody body bb) :
    Resolve.module_ o (oneFuncLowered .i32 body) = .ok (oneFuncOut bb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.module_of o h

theorem toCore_localGet (k : Fin 2) :
    Bridge.toCoreInstrs [.localGet k.val] = .ok [.localGet ⟨Convert.idx k.val⟩] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.toCore_localGet k

theorem toCore_binOp (o : Silmaril.Wasm.IntBinOp) :
    Bridge.toCoreInstrs [.binOp (tnum .i32 o)] = .ok [.intBinOp .i32 o] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.toCore_binOp o

theorem toCore_block {c : List Target.BInstr} {code : List Silmaril.Wasm.Instr}
    (h : Bridge.toCoreInstrs c = .ok code) :
    Bridge.toCoreInstrs [.block () (some (.valType .i32)) c] =
      .ok [.block (.value (.num (.int .i32))) code] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.toCore_block h

theorem toCore_if {ct ce : List Target.BInstr} {codet codee : List Silmaril.Wasm.Instr}
    (ht : Bridge.toCoreInstrs ct = .ok codet) (he : Bridge.toCoreInstrs ce = .ok codee) :
    Bridge.toCoreInstrs [.if () (some (.valType .i32)) ct ce] =
      .ok [.if_ (.value (.num (.int .i32))) codet codee] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.toCore_if ht he

theorem toCore_app {c₁ c₂ : List Target.BInstr} {k₁ k₂ : List Silmaril.Wasm.Instr}
    (h₁ : Bridge.toCoreInstrs c₁ = .ok k₁) (h₂ : Bridge.toCoreInstrs c₂ = .ok k₂) :
    Bridge.toCoreInstrs (c₁ ++ c₂) = .ok (k₁ ++ k₂) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.toCore_app h₁ h₂

/-- **Core projection** of the one-function payload: exactly `treeMod .i32 code`. -/
theorem toCoreModule_oneFunc {bb : List Target.BInstr} {code : List Silmaril.Wasm.Instr}
    (h : Bridge.toCoreInstrs bb = .ok code) :
    Bridge.toCoreModule (oneFuncPayload bb) = .ok (treeMod .i32 code, {}) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.toCoreModule_of h

/-- Resolution then Core projection of the one-function module. -/
theorem resolveToCore_oneFunc {body : List Target.TInstr} {bb : List Target.BInstr}
    {code : List Silmaril.Wasm.Instr} (h : ResolvesBody body bb)
    (hc : Bridge.toCoreInstrs bb = .ok code) :
    resolveToCore (oneFuncLowered .i32 body) = .ok (treeMod .i32 code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.resolveToCore_of h hc

/-! ## The nested `STree` model (`Param/STree/Defs`, with `STreeWriter.stBcode`) -/

open Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter

/-- Every tree's lowered body has the invariant, with the writer's `stBcode` as resolved body. -/
theorem resolves_st (e : STree) : ResolvesBody (stTcode e) (stBcode e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.resolves_st e

/-- `stBcode e` projects to `stCode e`. -/
theorem core_st (e : STree) : Bridge.toCoreInstrs (stBcode e) = .ok (stCode e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP.core_st e

/-- **Production resolution** of the nested `STree` module: exactly the writer's input `stOut e`,
under any resolver options. -/
theorem resolve_stLowered (o : Resolve.Options) (e : STree) :
    Resolve.module_ o (oneFuncLowered .i32 (stTcode e)) = .ok (stOut e) :=
  resolve_oneFunc o (resolves_st e)

/-- **Core projection** of the resolved payload: exactly `treeMod .i32 (stCode e)`. -/
theorem toCoreModule_stPayload (e : STree) :
    Bridge.toCoreModule (oneFuncPayload (stBcode e)) = .ok (treeMod .i32 (stCode e), {}) :=
  toCoreModule_oneFunc (core_st e)

/-- Resolution then Core projection of the nested `STree` module. -/
theorem resolveToCore_stLowered (e : STree) :
    resolveToCore (oneFuncLowered .i32 (stTcode e)) = .ok (treeMod .i32 (stCode e)) :=
  resolveToCore_oneFunc (resolves_st e) (core_st e)

end Silmaril.Wasm.Wax.Full.Decompile.Param
