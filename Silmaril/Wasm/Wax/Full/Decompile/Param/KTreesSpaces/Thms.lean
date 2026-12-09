module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesSpaces

/-! # Production index spaces and body traversals of the lowered `ktreesAst`-profile module

The second step of the resolve tail for `ktreesLowered fs` (`KTreesResolve.Defs`), after the
call lemma `KTreesResolve.resolve_bridge_call`.

**Index spaces** (`spaces_ktreesLowered`). Production `Resolve.spaces`, the resolver's first pass,
builds `kenv fs.length` from the fields of `ktreesLowered fs`: the type space `[t_0, t_1]`, the
function space `fnSpace fs.length = [f_0, …, f_(n-1)]`, and nothing else. This holds for every
`fs`, with no hypotheses. It discharges the function-space hypothesis of
`KTreesResolve.instr_tcall` at the module's own environment.

**Sugar expansion** (`expandChecked_ktreesLowered`). Production `SugarExpand.expandChecked`, the
resolver's first step, passes its shape check and returns `ktreesLowered fs` unchanged, for
every `fs`.

**One body** (`resolve_bridge_ktcode`). Take any environment whose locals are `[x_0, x_1]` and whose
function space is `fnSpace n`, and any tree whose call targets are all below `n`
(`KTree.callsBelow n`), with `n ≤ 2 ^ 32`. Then:
* production `Resolve.instrs` resolves `c.tcode` to a body `b`, leaving the type-use state
  unchanged;
* `Target.detachHints b` detaches no hints;
* production `Bridge.toCoreInstrs b` is exactly `c.code`, the tree's Wasm code, calls included.

The body has no labels (`labelNames_ktcode`) and no `ref.func` targets (`refFuncs_ktcode`).

**Conditions, and who needs them.**
* The resolver needs every call target to exist: `KTree.callsBelow n`. A call to a missing `$f_j`
  is an `unknown function` error (`KTreesResolve.resolve_fnSpace_ge`), so no unconditional
  module equation holds.
* Bridge needs the indices to fit: `n ≤ 2 ^ 32`.
* `callsOk` implies `callsBelow` (`callsBelow_of_callsOk`). Its other half, that the callee has the
  caller's width, is a typing and validation condition that neither the resolver nor Bridge reads.
  The same goes for distinct export names, which `decompile_ktreesMod` assumes: the resolver
  does not check them.

**Not covered.** The rest of `Resolve.module_` (type uses, the body loop, exports and the payload)
and `Bridge.toCoreModule`, lowering (`Task.lowerKTrees`) and binary encoding. No production code is
changed. `OpTreeResolve` and `CTreeResolve` proofs are used read-only.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Index spaces** of the lowered module. -/
theorem spaces_ktreesLowered (fs : List (String × KFn)) :
    Resolve.spaces (ktreesLowered fs).fields = .ok (kenv fs.length) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.spaces_ktrees fs

/-- **Sugar expansion** is the identity on the lowered module. -/
theorem expandChecked_ktreesLowered (fs : List (String × KFn)) :
    SugarExpand.expandChecked (ktreesLowered fs) = .ok (ktreesLowered fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.expandChecked_ktrees fs

/-- `callsOk` implies the resolver's condition. -/
theorem callsBelow_of_callsOk {t : Silmaril.Wasm.IntType} {ws : List Silmaril.Wasm.IntType}
    (c : KTree t) (h : c.callsOk ws = true) : c.callsBelow ws.length = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.callsBelow_of_callsOk c h

theorem labelNames_ktcode {t : Silmaril.Wasm.IntType} (c : KTree t) :
    Resolve.labelNames c.tcode = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.labelNames_ktcode c

theorem refFuncs_ktcode {t : Silmaril.Wasm.IntType} (c : KTree t) :
    Resolve.refFuncs c.tcode = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.refFuncs_ktcode c

/-- **One body**: resolve, detach hints, then Bridge, gives the tree's Wasm code. -/
theorem resolve_bridge_ktcode {t : Silmaril.Wasm.IntType} {env : Resolve.Env} {n : Nat}
    (hl : env.locals = #[some "x_0", some "x_1"]) (hf : env.funcs = fnSpace n)
    (hn : n ≤ 2 ^ 32) (c : KTree t) (hc : c.callsBelow n = true) :
    ∃ b, (∀ st, (Resolve.instrs env [] c.tcode).run st = .ok (b, st)) ∧
      Target.detachHints b = (b, []) ∧ Bridge.toCoreInstrs b = .ok c.code :=
  ⟨_, Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.resolve_ktcode env hl hf c hc,
    Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.detachHints_kbcode c,
    Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.toCore_kbcode hn c hc⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
