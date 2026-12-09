module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesResolve

/-! # Production resolution of the lowered direct call, with its conditions explicit

This is the first step of the resolve tail of compiling `ktreesMod fs` back to Wasm: production
`resolveToCore`, which is `Resolve.module_ {}` then `Bridge.toCoreModule`, applied to the model
`ktreesLowered fs` (`KTreesResolve.Defs`). It covers the one instruction the profile adds over
constant trees, the direct call `call $f_j` (`tcall j`).

* `resolve_fnSpace`: in the function space `fnSpace n = [f_0, …, f_(n-1)]`, production
  `Space.resolve` maps `$f_j` to `j` when `j < n`. `resolve_fnSpace_ge` gives the
  `unknown function` error when `j ≥ n`. The names `f_i` are distinct (`funcName_inj`), so there is
  never a duplicate binding.
* `instr_tcall`: production `Resolve.instr` maps `call $f_j` to `call j` in any environment whose
  function space is `fnSpace n`, for `j < n`, leaving the type-use state unchanged.
* `toCoreInstr_call`: production `Bridge.toCoreInstr` maps `call j` to the Core `call` of
  `Convert.idx j` when `j < 2 ^ 32`, which is exactly the instruction in `KTree.code`.
  `toCoreInstr_call_ge` gives the range error otherwise.
* `resolve_bridge_call`: both together for a call node of a function of `fs`. The bounds come
  from `callsOk` (the target exists, `j < fs.length`, at the caller's width) and
  `fs.length < 2 ^ 32`.

**Conditions.**
* The function-space hypothesis `env.funcs = fnSpace fs.length` is explicit here. That production
  `Resolve.module_` builds this space from `ktreesLowered fs` is the module-level step, still to
  come.
* `Task.lowerKTrees fs` (`KTreesResolve.Defs`), that production lowering produces
  `ktreesLowered fs`, is the separate lowering obligation. It is stated for every AST equal to
  `ktreesAst fs` up to locations, because `RoundTrip.pipeline` lowers the freshly parsed AST.
  Nothing here assumes or proves it. `KTreesResolve.Tests` checks it on samples, as executable
  evidence only.

**Not covered.** The rest of the body and module traversal, lowering, elaboration, and Wasm
binary encoding. No production resolver, Bridge, lowering or executable code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem funcName_inj {i j : Nat} (h : Convert.funcName i = Convert.funcName j) : i = j :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesResolve.funcName_inj h

/-- **The namespace lookup**, in range. -/
theorem resolve_fnSpace {n j : Nat} (h : j < n) :
    (fnSpace n).resolve "function" (.id (Convert.funcName j)) = .ok j :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesResolve.resolve_fnSpace h

/-- The namespace lookup, out of range. -/
theorem resolve_fnSpace_ge {n j : Nat} (h : n ≤ j) :
    (fnSpace n).resolve "function" (.id (Convert.funcName j)) =
      .error s!"unknown function ${Convert.funcName j}" :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesResolve.resolve_fnSpace_ge h

/-- **Resolve the call.** -/
theorem instr_tcall {env : Resolve.Env} (ls : Resolve.Labels) (st : Resolve.TypeUses) {n j : Nat}
    (hf : env.funcs = fnSpace n) (h : j < n) :
    (Resolve.instr env ls (tcall j)).run st = .ok (.call j, st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesResolve.instr_tcall ls st hf h

/-- **Bridge the call**, in range. -/
theorem toCoreInstr_call {j : Nat} (h : j < 2 ^ 32) :
    Bridge.toCoreInstr (.call j) = .ok (.call ⟨Convert.idx j⟩) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesResolve.toCoreInstr_call h

/-- Bridge the call, out of range. -/
theorem toCoreInstr_call_ge {j : Nat} (h : 2 ^ 32 ≤ j) :
    Bridge.toCoreInstr (.call j) = .error (.range "function index" j) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesResolve.toCoreInstr_call_ge h

/-- `callsOk` at a call node. -/
theorem callsOk_call {t : Silmaril.Wasm.IntType} {ws : List Silmaril.Wasm.IntType} {j : Nat}
    {a b : KTree t} (h : (KTree.call j a b).callsOk ws = true) :
    ws[j]? = some t ∧ j < ws.length ∧ a.callsOk ws = true ∧ b.callsOk ws = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesResolve.callsOk_call h

/-- **The call, resolved and bridged**, from `callsOk` and the function count. -/
theorem resolve_bridge_call {fs : List (String × KFn)} (hlen : fs.length < 2 ^ 32)
    {t : Silmaril.Wasm.IntType} {j : Nat} {a b : KTree t}
    (hc : (KTree.call j a b).callsOk (fs.map fun q => q.2.1) = true) {env : Resolve.Env}
    (hf : env.funcs = fnSpace fs.length) (ls : Resolve.Labels) (st : Resolve.TypeUses) :
    (Resolve.instr env ls (tcall j)).run st = .ok (.call j, st) ∧
      Bridge.toCoreInstr (.call j) = .ok (.call ⟨Convert.idx j⟩) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesResolve.resolve_bridge_call hlen hc hf ls st

/-- The call's Core instruction is the last instruction of the call node's code. -/
theorem code_call {t : Silmaril.Wasm.IntType} (j : Nat) (a b : KTree t) :
    (KTree.call j a b).code = a.code ++ b.code ++ [.call ⟨Convert.idx j⟩] := rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
