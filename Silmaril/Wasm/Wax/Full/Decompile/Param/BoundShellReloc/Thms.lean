module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundShellReloc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeFieldReloc.Defs
public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundShellReloc

@[expose] public section

/-! # Body-independent relocation facts for the bound module shell

`boundModuleAst t ws` is the two-parameter `run` module with an arbitrary body `ws`;
`boundField t ws` is its function field. Two facts here hold for **every** body.

* **Shell inversion** (`boundField_of_reloc`). A field `f` with
  `relocLocatedField l f = relocLocatedField l (boundField t ws)` is
  `.func x ty (some s) (none, bs) as` where:
  - `x` is named `f_0`;
  - `TreeSignLike t s` holds: parameters named `x_0` and `x_1` at any locations, of type `vt`,
    with result `[vt]`;
  - the attributes are relocation-equal to `[export "run"]`;
  - the body satisfies only `relocInstrs l bs = relocInstrs l ws`.
* **No statement items under relocation.**
  - `instrChildren_reloc`: `instrChildren (relocDesc l d) = (instrChildren d).map (relocInstr l)`.
  - `instrItems_reloc_nil`: `instrItems (relocInstr l i) = [] ↔ instrItems i = []`.
  - `body_instrItems_nil_of_reloc`: emptiness transfers between relocation-equal bodies. So the
    owner-mode premise of `lowerField_func_owner` holds for `bs` whenever it holds for `ws`.

**Boundary: the actual body's elaboration witness.** These facts do not relate the elaboration
of `bs` to that of `ws`. Any use of the relocated shell must supply, for the actual body `bs`,
the result of `Elab.run fenv (elabFuncWith cfg ps [vt] bs loc none)` together with the store
facts its typed lowering needs. For rotation-free operator trees, `elabFuncWith_shaped`
provides that witness at arbitrary locations. Nothing here claims that production elaboration
is invariant under relocation. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile

theorem boundModuleAst_eq (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) :
    (boundModuleAst t ws)[1]? = some (boundField t ws) := rfl

theorem boundField_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc))
    (f : Located (ModuleField Loc))
    (hf : relocLocatedField l f = relocLocatedField l (boundField t ws)) :
    ∃ x ty s bs as, f.desc = .func x ty (some s) (none, bs) as ∧ TreeSignLike t s ∧
      relocInstrs l bs = relocInstrs l ws ∧ x.desc = Convert.funcName 0 ∧
      as.map (relocAttribute l) = [Convert.stringAttr "export" "run"].map (relocAttribute l) :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamBoundShellReloc.boundField_of_reloc
    l t ws f hf

theorem instrChildren_reloc (l : Loc) (d : InstrDesc Loc) :
    Conditions.instrChildren (relocDesc l d) = (Conditions.instrChildren d).map (relocInstr l) :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamBoundShellReloc.instrChildren_reloc
    l d

theorem instrItems_reloc_nil (l : Loc) (i : Instr Loc) :
    Conditions.instrItems (relocInstr l i) = [] ↔ Conditions.instrItems i = [] :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamBoundShellReloc.instrItems_reloc_nil
    l i

theorem body_instrItems_nil_of_reloc (l : Loc) (bs ws : List (Instr Loc))
    (h : relocInstrs l bs = relocInstrs l ws) (hw : ws.flatMap Conditions.instrItems = []) :
    bs.flatMap Conditions.instrItems = [] :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamBoundShellReloc.body_instrItems_nil_of_reloc
    l bs ws h hw

end Silmaril.Wasm.Wax.Full.Decompile.Param
