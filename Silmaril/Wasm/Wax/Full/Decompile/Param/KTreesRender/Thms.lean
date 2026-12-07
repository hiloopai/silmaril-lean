module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesRender.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesRender

/-! # Production render of every module of constant-tree functions with direct calls

These hold for **every** list `fs` of (export name, function) pairs, with no hypotheses. They
cover every function index, both widths and every `KTree` body.

* `field_type`: production `Render.field` prints each type field `binTypeField t` as
  `ktypeText t`.
* `field_kfn`: production `Render.field` prints function `i`'s field `ktreeFnField i f name` as
  `kfieldText i f name`. The body is #9129's `render_ktree` at indentation `1` and statement
  level.
* `render_ktreesAst`: production `Render.render` prints `ktreesAst fs` as `ktreesText fs`.
* `decompile_render_ktreesMod`: decompile followed by render gives `ktreesText fs`, under
  `decompile_ktreesMod`'s own hypotheses (fewer than `2 ^ 32` functions, distinct export names,
  `callsOk`).

**Export names.** No representability condition is needed to *render*. Production
`Render.stringLit` prints a name from its UTF-8 bytes and is total, exactly as in the `Many*`
lane (`ManyRender.field_constFn` has no hypothesis on names either). Whether the lexer reads every
printed name back is the lexer step's question (compare `LexInt.lexManyConstText`, which holds
for every list of names).

**Not covered here.** Lexing and parsing the module text (the next increments), lowering, and
bytes. `KTrees.Defs` and `CTrees.Defs` are used read-only.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Render** a type field. -/
theorem field_ktype (t : Silmaril.Wasm.IntType) :
    Render.field (binTypeField t).desc = .ok (ktypeText t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesRender.field_type t

/-- **Render** a function field, at any index, width and export name. -/
theorem field_kfn (i : Nat) (f : KFn) (name : String) :
    Render.field (ktreeFnField i f name).desc = .ok (kfieldText i f name) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesRender.field_kfn i f name

/-- **Render** the module. -/
theorem render_ktreesAst (fs : List (String × KFn)) :
    Render.render (ktreesAst fs) = .ok (ktreesText fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesRender.render_ktreesAst fs

/-- **Decompile then render.** -/
theorem decompile_render_ktreesMod (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    (Convert.decompile (ktreesMod fs) >>= fun a =>
      (Render.render a).mapError Convert.DecompileError.outOfDomain) = .ok (ktreesText fs) := by
  rw [decompile_ktreesMod fs hlen hnd hcalls]
  exact congrArg (Except.mapError _) (render_ktreesAst fs)

end Silmaril.Wasm.Wax.Full.Decompile.Param
