module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRender.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Many.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamManyRender

@[expose] public section

/-! # The production renderer on any number of exported constant functions

The following hold for **every** list `fs` of (export name, literal) pairs.

* `field_constFn`: the production `Render.field` of function `i`'s field is `fnFieldText i`. Its
  arguments are the literal's spelling and the export name, the latter exactly as
  `Render.stringLit` prints its UTF-8 bytes. The proof is one per-field equation for every index,
  literal sign, digit string and name, by kernel evaluation and character-list normalization.
* `render_manyConstI32`: the production `Render.render` of `manyConstAst fs` is
  `manyConstText fs`. The proof goes through the renderer's `mapM` over fields by list induction
  (`mapM_ok`) and `String.join_cons`.
* `decompile_render_manyConstI32`: decompile followed by render gives `manyConstText fs`, under
  the decompile theorem's hypotheses.

**Kept separate:**
* Whether the full parser reads `manyConstText fs` back. That depends on the export names: the
  printer escapes every byte, but this file states no condition under which the result is in
  the parser's language.
* Lowering and the byte entry.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Per-field render equation.** -/
theorem field_constFn (i : Nat) (p : String × BitVec 32) :
    Render.field (constFnField i (Convert.intLit .i32 p.2) p.1).desc =
      .ok (fnFieldText i (Literal.intSpelling p.2) p.1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.field_constFn i p

/-- **Render, any number of exported constant functions.** -/
theorem render_manyConstI32 (fs : List (String × BitVec 32)) :
    Render.render (manyConstAst fs) = .ok (manyConstText fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.render_many fs

/-- **Decompile then render.** -/
theorem decompile_render_manyConstI32 (fs : List (String × BitVec 32)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) :
    (Convert.decompile (manyConstI32 fs) >>= fun a =>
      (Render.render a).mapError Convert.DecompileError.outOfDomain) = .ok (manyConstText fs) := by
  rw [decompile_manyConstI32 fs hlen hnd]
  exact congrArg (Except.mapError _) (render_manyConstI32 fs)

end Silmaril.Wasm.Wax.Full.Decompile.Param
