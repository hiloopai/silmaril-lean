module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerCompose.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeLowerK

/-! # Constant trees through the `KTree` elaboration and typed-body lowering

**Compatibility.** These facts were checked, not assumed.
* `CTree.toK` keeps the Wax expression and the lowered code (`CTree.wax_toK`,
  `CTree.tcode_toK`). It is call-free, so `callsOk` holds against any width list, and no
  function signature is ever looked up.
* The constant-tree module `ctreeAst t c` is the single-function bound shell
  `boundModuleAst t [c.wax]`, by `rfl`. That shell's driver context has the registered lanes and
  the identity `remap` (`remap_bound`).

**The per-body interface** (`CTree.typedBody`). Take a located body `ib` that relocates to
`c.wax`, under any elaboration environment and function-reference configuration. Assume
`c.toK.elabDepth ≤ 99998`. Then:
* production `elabFuncWith` on the `run` signature returns one typed instruction;
* that instruction lowers to exactly `c.tcode` from the `run` entry state, which is left
  unchanged, so no local is allocated. This holds for any lanes `lanesWith L` and any type
  information whose `remap` is the identity.

This is the `hel` / `hcode` pair a single-function driver consumes. It composes the merged
pieces read-only: elaboration (`KTree.elabFuncWith_shaped`, #9219), the bridge
(`lowTyped_typedAt`, #9235) and the traversal (`lowerWith_lowTyped`, #9218).

**The decompiler's own module** (`lowerModule_ctreeAst`, `compileCore_ctreeAst`). Production
`Lower.lowerModule (ctreeAst t c)` is `ctreeLowered t c`, and `RoundTrip.compileCore` gives
`treeMod t c.code`. Both go through the bound-shell driver `lowerModule_boundModuleAst_of`. This
covers every constant tree, rotations and literals of every bit pattern included. The only
premise is the depth bound.

**Not covered.** `Task.lowerCTree` quantifies over every parse at arbitrary locations. That needs
the located single-function driver, which belongs to the driver lane (#9217). Its body premises
are exactly `CTree.typedBody`. No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower

theorem CTree.wax_toK {t : Silmaril.Wasm.IntType} (c : CTree t) : c.toK.wax = c.wax :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.wax_toK c

theorem CTree.tcode_toK {t : Silmaril.Wasm.IntType} (c : CTree t) : c.toK.tcode = c.tcode :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.tcode_toK c

theorem ctreeAst_eq_bound (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ctreeAst t c = boundModuleAst t [c.wax] := rfl

theorem remap_bound (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) (n : String) :
    (boundFieldCtx t ws).info.remap n = n :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.remap_bound ws n

/-- **The per-body interface** of a constant tree. -/
theorem CTree.typedBody {t : Silmaril.Wasm.IntType} (c : CTree t)
    (fr : List (String × String × Bool)) (fenv : ModuleEnv) (ib : Instr Loc)
    (hb : relocInstrs Loc.dummy [ib] = [c.wax]) (hd : c.toK.elabDepth ≤ 99998) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0)
    (hx1 : x1.desc = Convert.localName 1) :
    ∃ ti store, Elab.run fenv (elabFuncWith (configWith fr false)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [ib] loc none) = .ok ([ti], store) ∧
      ∀ (L : GC.LEnv) (info : TypeInfo), (∀ n, info.remap n = n) →
        (([ti].mapM (lowerWith (lanesWith L))).run ⟨store, info⟩).run
            (Fragment.lowerEntry none (treeSign t).params) =
          .ok ([c.tcode], Fragment.lowerEntry none (treeSign t).params) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.typedBody c fr fenv ib hb hd loc x0 x1 hx0 hx1

/-- **Production lowering of the decompiler's constant-tree AST.** -/
theorem lowerModule_ctreeAst {t : Silmaril.Wasm.IntType} (c : CTree t)
    (hd : c.toK.elabDepth ≤ 99998) :
    Lower.lowerModule (ctreeAst t c) = .ok (ctreeLowered t c) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.lowerModule_ctreeAst c hd

/-- **Lower, resolve and project** the decompiler's constant-tree AST. -/
theorem compileCore_ctreeAst {t : Silmaril.Wasm.IntType} (c : CTree t)
    (hd : c.toK.elabDepth ≤ 99998) :
    RoundTrip.compileCore (ctreeAst t c) = .ok (treeMod t c.code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.compileCore_ctreeAst c hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
