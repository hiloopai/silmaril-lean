module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSeqElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytesFixpoint.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwLowerAt

@[expose] public section

/-! # `Task.lowerPw`: the parameter-write lowering premise, discharged

`lowerPw_of` proves `Task.lowerPw t ws e` when every write's value and the returned value are
rotation-free and within the production fuel. Production `Lower.lowerModule` then gives exactly
`pwLowered t ws e` on every module `SameUpToLoc` the decompiled AST
`xtreesAstL [("run", pwFn t ws e)]`, which includes the module `parseString` returns. The proof:

* `XTreeSource`'s `ast_pw` writes the AST as the bound shell around the body: each write
  `x_k = e_k`, then the value.
* The shell inversion `sameUpToLoc_boundModuleAst_iff` gives the located shell
  `boundModuleAstAt t ls bs` around a relocated body `bs`. That body is the writes `js`
  (`PwSetReady`, by `pwSetReady_of_reloc`), then a value `i` shaped as `e`.
* For the located driver `lowerModule_boundModuleAstAt_of` (#9217):
  * `hel` is `elabFuncWith_pw`;
  * `hcode` is `mapM_pw_code`, with `pwTcode t ws e` as the flattened code;
  * the post-pass conditions are `BoundLowerCompose`'s `hrefs_pw` and `hfun_pw`, and the
    function-entry allocation is empty.

  The located remapping equals the unlocated one, so the output is `pwLowered t ws e`
  (`out_pw`).

Corollaries:
* `pipeline_pw`: production `RoundTrip.pipeline` (decompile, render, parse, lower, resolve, Core
  projection) returns `pwMod t ws e`.
* `pwMod_bytes_fixpoint`: within the encoder bound, the encoder's bytes go through
  `decompileBytes`, `render`, `parseString` and `compileCore`, and re-encoding gives the same
  bytes.

**Bounds, all explicit:**
* every write's value: `NoRot` and `depth ≤ 99997` (`set`, then check position);
* the returned value: `NoRot` and `depth ≤ 99999`;
* for the fixpoint only, the encoder bound `pwBound ws e + 8 < 2 ^ 32`.

The production fuel is `100000`. Trees with `rotl`/`rotr` are excluded. The round trip is
structural, through production's own stages; there is no semantic claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The parameter-write lowering premise**, for rotation-free trees within the production
fuel. -/
theorem lowerPw_of (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hwr : ∀ w ∈ ws, w.2.NoRot) (hwd : ∀ w ∈ ws, w.2.depth ≤ 99997) (hr : e.NoRot)
    (hd : e.depth ≤ 99999) : Task.lowerPw t ws e :=
  Proofs.Wasm.Wax.Full.Decompile.ParamPwLowerAt.lowerPw_of t ws e hwr hwd hr hd

/-- **The production pipeline returns the parameter-write module.** -/
theorem pipeline_pw (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hwr : ∀ w ∈ ws, w.2.NoRot) (hwd : ∀ w ∈ ws, w.2.depth ≤ 99997) (hr : e.NoRot)
    (hd : e.depth ≤ 99999) : RoundTrip.pipeline (pwMod t ws e) = .ok (pwMod t ws e) :=
  pipeline_pw_of t ws e (lowerPw_of t ws e hwr hwd hr hd)

/-- **The exact-bytes fixpoint** of the parameter-write profile, within the production fuel
and the encoder bound. -/
theorem pwMod_bytes_fixpoint (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree))
    (e : OpTree) (hwr : ∀ w ∈ ws, w.2.NoRot) (hwd : ∀ w ∈ ws, w.2.depth ≤ 99997)
    (hr : e.NoRot) (hd : e.depth ≤ 99999) (hbound : pwBound ws e + 8 < 2 ^ 32) :
    ∃ bs str p, Silmaril.Wasm.Binaryen.Exe.encodeModule? (pwMod t ws e) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", pwFn t ws e)]) ∧
      Render.render (xtreesAstL [("run", pwFn t ws e)]) = .ok str ∧
      parseString str = .ok p ∧
      RoundTrip.compileCore p = .ok (pwMod t ws e) ∧
      Silmaril.Wasm.Binaryen.Exe.encodeModule? (pwMod t ws e) = .ok bs :=
  pwMod_bytes_fixpoint_of t ws e (lowerPw_of t ws e hwr hwd hr hd) hbound

end Silmaril.Wasm.Wax.Full.Decompile.Param
