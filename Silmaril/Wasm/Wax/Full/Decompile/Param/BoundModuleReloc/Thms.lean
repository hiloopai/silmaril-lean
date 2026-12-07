module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundModuleReloc

@[expose] public section

/-! # Relocation of the two-parameter `run` module: shell and body equivalences

The conditional lowering driver (`BoundLowerCompose`) and its operator-tree instance
(`TreeLowerCompose`) lower `boundModuleAst t ws` at its own locations. A parsed module only
agrees with it up to locations (`SameUpToLoc`). This file proves the shell and body equivalences
that bridge the two. It does not lower anything.

**Shell.** `sameUpToLoc_boundModuleAst_iff`: `p` is `SameUpToLoc` `boundModuleAst t ws` exactly
when `p = boundModuleAstAt t ls bs` for some shell locations `ls` and a body `bs` that is
relocation-equal to `ws`. So the shell is the same up to its fourteen locations, and only the
body needs a body-level argument. `boundModuleAstAt_dummy` recovers `boundModuleAst`.
`BoundShellReloc.boundField_of_reloc` gives the function field only up to `TreeSignLike` and
relocation-equal attributes. The located driver needs the exact located shell, as `constAstAt`
does for the constant template.

**Body-side equivalences**, for the typed lowering at the located shell:
* `lowerEntry_boundSigAt`: lowering starts from the same state, `Fragment.lowerEntry`, whatever the
  signature's locations;
* `noHints_of_reloc`: a body relocation-equal to a rotation-free `e.wax` carries no hints, as
  `mapM_typedAt_entry_code` requires.

**Not covered here, and still needed for the parsed module:**
1. **The driver at the located shell.** `lowerModule (boundModuleAstAt t ls ws)` under the
   elaboration and lowering premises. The located environment from `collectEnv` holds the type
   field's located parameters, so this restates the `BoundLowerDriver` and `BoundLowerCompose`
   stages with `ls` symbolic, as `LowerDriverConst` does with `*_at`.
2. **The body premises at the relocated body `bs`.** For rotation-free trees,
   `elabFuncWith_of_reloc` or `elabFuncWith_shaped` (elaboration),
   `OpTreeFieldReloc.treeField_func_of_reloc` (shape), `typedInt_of_storeInv` (typing),
   `noHints_of_reloc` and `mapM_typedAt_entry_code` (lowering). These belong to the elaboration
   lane and are not restated here.
3. **The composition** into `Task.lowerTree`. It is not claimed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- With every location `Loc.dummy`, the located module is `boundModuleAst`. -/
theorem boundModuleAstAt_dummy (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) :
    boundModuleAstAt t .dummy ws = boundModuleAst t ws := rfl

/-- **Shell inversion.** A module relocation-equal to `boundModuleAst t ws` is the located shell
around a relocation-equal body. -/
theorem boundModuleAstAt_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc))
    {p : Module Loc} (H : relocModule l p = relocModule l (boundModuleAst t ws)) :
    ∃ ls bs, p = boundModuleAstAt t ls bs ∧ relocInstrs l bs = relocInstrs l ws :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundModuleRelocP.boundModuleAstAt_of_reloc l t ws H

/-- The converse: every located shell around a relocation-equal body is relocation-equal. -/
theorem reloc_boundModuleAstAt (l : Loc) (t : Silmaril.Wasm.IntType) (ls : BoundLocs)
    (bs ws : List (Instr Loc)) (h : relocInstrs l bs = relocInstrs l ws) :
    relocModule l (boundModuleAstAt t ls bs) = relocModule l (boundModuleAst t ws) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundModuleRelocP.reloc_bound_of l t ls bs ws h

/-- **Equality up to locations**, characterized. -/
theorem sameUpToLoc_boundModuleAst_iff (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc))
    (p : Module Loc) :
    SameUpToLoc p (boundModuleAst t ws) ↔
      ∃ ls bs, p = boundModuleAstAt t ls bs ∧ relocInstrs ⟨0, 0⟩ bs = relocInstrs ⟨0, 0⟩ ws :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundModuleRelocP.sameUpToLoc_iff t ws p

/-- Lowering starts from the same state at every signature location. -/
theorem lowerEntry_boundSigAt (t : Silmaril.Wasm.IntType) (ls : BoundLocs) :
    Fragment.lowerEntry none (boundSigAt t ls).params =
      Fragment.lowerEntry none (treeSign t).params := rfl

/-- A body relocation-equal to a rotation-free tree carries no hints. -/
theorem noHints_of_reloc (l : Loc) (e : OpTree) (i : Instr Loc) (he : e.NoRot)
    (h : relocInstr l i = relocInstr l e.wax) : e.NoHints i :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundModuleRelocP.noHints_of_reloc l e i he h

end Silmaril.Wasm.Wax.Full.Decompile.Param
