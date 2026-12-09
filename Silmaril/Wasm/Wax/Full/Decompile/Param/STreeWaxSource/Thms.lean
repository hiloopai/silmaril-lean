module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeWaxSource

@[expose] public section

/-! # Production decompilation of nested `STree` bodies

The decompiler theorem is obtained by packaging `STree` as the existing `ETree` profile. The
resulting AST is definitionally the two-parameter `run` shell around `STree.wax`, up to the
explicit structural identities below. Rendering and source parsing are separate stages and are
not assumed here.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The stack code of the `ETree` packaging is the shared Core code. -/
theorem STree.toE_code (e : STree) : e.toE.code = stCode e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxSource.toE_code e

/-- The production conversion of the `ETree` packaging has no statement prefix. -/
theorem STree.toE_pw (e : STree) : e.toE.pw = ([], e.wax) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxSource.toE_pw e

/-- Every packaged `STree` has the declared `i32` result type. -/
theorem STree.toE_ty (sigs : List NumSig) (e : STree) :
    e.toE.ty? [.int .i32, .int .i32] sigs = some (.int .i32) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxSource.toE_ty sigs e

/-- The `etreesMod` packaging is definitionally the shared `treeMod` shell. -/
theorem stMod_eq (e : STree) :
    etreesMod [("run", stEFn e)] = treeMod .i32 (stCode e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxSource.stMod_eq e

/-- The packaged AST is the canonical one-function shell around `STree.wax`. -/
theorem stAst_eq_bound (e : STree) : stAst e = boundModuleAst .i32 [e.wax] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxSource.stAst_eq_bound e

/-- **Production decompilation of every nested `STree` body.** -/
theorem decompile_stTree (e : STree) :
    Convert.decompile (treeMod .i32 (stCode e)) = .ok (stAst e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxSource.decompile_stTree e

/-- The decompiler result is exactly the canonical shell around the shared Wax expression. -/
theorem decompile_stTree_bound (e : STree) :
    Convert.decompile (treeMod .i32 (stCode e)) = .ok (boundModuleAst .i32 [e.wax]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxSource.decompile_stTree_bound e

end Silmaril.Wasm.Wax.Full.Decompile.Param
