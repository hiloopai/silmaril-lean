module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeDriver.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeDriver

@[expose] public section

/-! # The located-driver seam for declared-local bodies with `LTree` operands

`lowerModule_dlBody` takes the parametric body `dlBody t nl ws e`:
* the declarations `let x_k: T;`;
* the writes `x_k = a`, with `a : LTree (2 + nl)` and `k < 2 + nl`;
* the value `e : LTree (2 + nl)`.

Any leaf reads a parameter or a declared local. For every module `SameUpToLoc` the bound shell
around that body, production `Lower.lowerModule` returns the explicit lowered module: the type
field and the function field with locals `dlLocals t nl` (`x_2, …, x_{nl+1}`) and code
`dlTcode t ws e`, both under the shell's remapping.

The proof composes the located driver `lowerModule_boundModuleAstAt_of` (#9217) with:
* `body_of_reloc_dl` (the relocated body's shapes);
* `elabFuncWith_dl` and `mapM_dl_code` (#9381);
* the declarations' allocation (#9313);
* the code-shape lemmas `hrefs_dl` and `hfun_dl` for the post-pass conditions.

**This is a seam, not a profile result.** The shared source/body profile is defined in the source
lane (2e134656, #8720). It meets this theorem by proving its AST equals
`boundModuleAst t (dlBody t nl ws e)`. Its lowered target is then this module, which is
`dLowered`-shaped once the remapping fixes `t_0`.

**Premises, all explicit:**
* every write is rotation-free, has a visible target `k < 2 + nl`, and its value has
  `depth ≤ 99997`;
* the value is rotation-free with `depth ≤ 99999`.

Initialization is not a premise: integer locals have a default value, so every leaf's read is
accepted (`LocalsTypedN` from `DInv`, #9338). Hints are absent by relocation. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The driver seam** for the parametric declared-local `LTree` body. -/
theorem lowerModule_dlBody (t : Silmaril.Wasm.IntType) (nl : Nat)
    (ws : List (Nat × LTree (2 + nl))) (e : LTree (2 + nl))
    (hwr : ∀ w ∈ ws, w.2.NoRot) (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth ≤ 99997)
    (her : e.NoRot) (hed : e.depth ≤ 99999) (p : Module Loc)
    (hp : SameUpToLoc p (boundModuleAst t (dlBody t nl ws e))) :
    Lower.lowerModule p = .ok
      { name := none,
        fields := [boundTypesField t (boundFieldCtx t (dlBody t nl ws e)).info.remap,
          boundFuncOut t (boundFieldCtx t (dlBody t nl ws e)).info.remap (dlLocals t nl)
            (dlTcode t ws e)] } :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeDriver.lowerModule_dlBody t nl ws e hwr hw her hed p
    hp

end Silmaril.Wasm.Wax.Full.Decompile.Param
