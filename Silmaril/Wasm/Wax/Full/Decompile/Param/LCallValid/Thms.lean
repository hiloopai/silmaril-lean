module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LocalSeqB.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTail.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallValid

/-! # Production resolution and Wax's validator on the `LCall` family

The `LCall` family (`Param/LCall/Defs`) is typed multi-function code. Each function has `nl`
declared locals, writes any local (`local.set`), reads any local (`local.get`), and makes direct
calls. This file characterizes what production resolution returns for its lowered module
`multiLowered (lcFns fs)`, and when Wax's validator accepts it.

**Static requirements, stated explicitly** (`LCTyped fs`, decidable as `lcCallsOk fs`):
* **calls:** every `call j` targets an existing function (`j < fs.length`) **whose width is the
  caller's**, so its signature `(t, t) → t` matches the operands and the result;
* **locals:** every local index is below `2 + nl` and has the function's width. This holds by
  construction (`Fin (2 + nl)`, one width per function), so it is not a premise;
* **exports:** the export names must be distinct. This is the only module-level condition;
  export indices are in range by construction.

**Results, in four separate layers.**
1. **Resolution** (`resolve_lcFns`): when every call is below the function count, production
   `Resolve.module_ {}` returns exactly `lcOutput fs`. Its payload is `lcPayload fs`, with
   bodies `lcBcode f` (`LCallResolve`). Typing is not needed.
2. **Function bodies** (`bodyB_lcBcode`, `codeTypedB_lcPayload`): the declarative judgement with
   bottom types (`BodyB`, `CodeTypedB`) for each typed body. `bodyB_lcBcode` holds in any
   context giving the locals their width and each typed callee its signature. These are
   body-level facts only and say nothing about the rest of the module.
3. **The other module checks**, each discharged on `lcPayload fs`:
   * `checkTypes_lcPayload`: the type section passes;
   * `checkDecls_lcPayload`: the declarations pass exactly when the export names are distinct;
   * `proposals_lcPayload`: the payload uses no proposals;
   * `fragF2T_lcBcode`: every body is in `fragF2T`, the fragment of
     `CompleteTail.checkModule_ok_iff_bodyB`.
4. **Module acceptance**, composed from 1–3 through `checkModule_ok_iff_bodyB`:
   * `checkModule_lcPayload`: **assuming `LCTyped fs`**, the verdict is `ok` **exactly when the
     export names are distinct**, for either value of the custom descriptors flag `cd`. The
     payload has no proposals, so no custom descriptors occur.
   * `validate_lcOutput`: the same for production `Pipeline.validate`, also assuming `LCTyped fs`;
   * `checkModule_lcFns`: the same for any output `o` that production resolution returns, also
     assuming `LCTyped fs`;
   * `resolve_validate_lcFns`: typed functions with distinct names resolve and validate.

**Scope of the acceptance iff.** The distinct-export iff is stated **only under `LCTyped fs`**.
It is not a characterization of every resolved `LCall` module. Resolution needs only that calls
are below the function count, so untyped families with a cross-width call also resolve (layer 1).
For those, **no general statement is proved**: there is no theorem that every untyped family is
rejected, and no iff of the form `checkModule … = .ok ↔ LCTyped fs ∧ Nodup`. The `bad` instance
in `Tests` (`reject_bad`) is **only a negative fixture**. It shows one cross-width call that
resolves but is rejected, checked by `decide +kernel` on the production checker.

**No fuel, no size bound, no validator-success premise.** The only bound is `LCFn.bounded`
(`2 + nl < 2 ^ 32`), carried by the family.

**Not here:** lowering from source (`Lower.lowerModule`), the WAT read-back (`LCallWat`), the
binary writer, structured bodies (`block`, `if`), `local.tee`, and non-`(t, t) → t` callees.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Validate

/-! ## Typing -/

/-- Tree typing is the existing decidable `LCTree.callsOk`. -/
theorem lcTreeTyped_iff {ws : List Silmaril.Wasm.IntType} {t : Silmaril.Wasm.IntType} {n : Nat}
    (c : LCTree t n) : LCTreeTyped ws c ↔ c.callsOk ws = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallValidP.lcTreeTyped_iff c

/-- **The family's typing is the existing decidable `lcCallsOk`.** -/
theorem lcTyped_iff (fs : List (String × LCFn)) : LCTyped fs ↔ lcCallsOk fs = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallValidP.lcTyped_iff fs

/-- Typed functions call only existing functions. -/
theorem LCTyped.callsBelow {fs : List (String × LCFn)} (ht : LCTyped fs) {p : String × LCFn}
    (hp : p ∈ fs) : p.2.callsBelow fs.length = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallValidP.fn_callsBelow ht hp

/-! ## 1. Resolution -/

/-- **Production resolution of the lowered module**, exactly, when every call targets an
existing function. -/
theorem resolve_lcFns (fs : List (String × LCFn))
    (hc : ∀ p ∈ fs, p.2.callsBelow fs.length = true) :
    Resolve.module_ {} (multiLowered (lcFns fs)) = .ok (lcOutput fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallValidP.resolve_lc fs hc

/-- `lcPayload fs` is #9867's `multiPayload` for any choice of bodies agreeing with `lcBcode`. -/
theorem multiPayload_lcFns (fs : List (String × LCFn)) (R : MFn → List Target.BInstr)
    (hR : ∀ p ∈ fs, R p.2.toM = lcBcode p.2) : multiPayload (lcFns fs) R = lcPayload fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallValidP.multiPayload_lc fs R hR

/-! ## 2. Function bodies (body-level only) -/

/-- **A typed body is `BodyB`** in any context where the locals `0 … nl+1` have the function's
width, the result is that width, and each typed callee has signature `(t, t) → t`. -/
theorem bodyB_lcBcode {C : Ctx} {ws : List Silmaril.Wasm.IntType} {f : LCFn}
    (hl : LocalsAt C (bval f.t) (2 + f.nl)) (hr : C.returns = [bval f.t])
    (hcall : ∀ j, ws[j]? = some f.t → C.funcSig? j = some ([bval f.t, bval f.t], [bval f.t]))
    (ht : LCFnTyped ws f) (n : Nat) : BodyB C n (lcBcode f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallValidP.bodyB_lc hl hr hcall ht n

/-- **Every code entry of `lcPayload fs` is `CodeTypedB`**, for typed `fs`. -/
theorem codeTypedB_lcPayload (fs : List (String × LCFn)) (ht : LCTyped fs) (cd : Bool) :
    ∀ p ∈ (lcPayload fs).code.zipIdx, CodeTypedB (lcPayload fs) cd p :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallValidP.codeTypedB_lc fs ht cd

/-! ## 3. The other module checks -/

/-- The type section passes. -/
theorem checkTypes_lcPayload (fs : List (String × LCFn)) :
    checkTypes (lcPayload fs).types = .ok () :=
  checkTypes_multiPayload [] fun _ => []

/-- The declarations pass exactly when the export names are distinct. -/
theorem checkDecls_lcPayload (fs : List (String × LCFn)) (ht : LCTyped fs) (cd : Bool) :
    checkDecls (lcPayload fs) (moduleCtx (lcPayload fs) cd) = .ok () ↔
      (fs.map Prod.fst).Nodup :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallValidP.checkDecls_lc fs ht cd

/-- The payload uses no proposals. -/
theorem proposals_lcPayload (fs : List (String × LCFn)) : (lcPayload fs).proposals = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallValidP.proposals_lc fs

/-- Every body is in the fragment of `CompleteTail.checkModule_ok_iff_bodyB`. -/
theorem fragF2T_lcBcode (f : LCFn) : fragF2T (lcBcode f) = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallValidP.fragF2T_lcBcode f

/-! ## 4. Module acceptance -/

/-- **Wax's validator on the resolved payload**: assuming `LCTyped fs`, `ok` exactly when the
export names are distinct, for either value of the custom descriptors flag. Nothing is stated
for untyped `fs`. -/
theorem checkModule_lcPayload (fs : List (String × LCFn)) (ht : LCTyped fs) (cd : Bool) :
    checkModule (lcPayload fs) cd = .ok ↔ (fs.map Prod.fst).Nodup :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallValidP.checkModule_lc fs ht cd

/-- **Production validation** of the resolver's output, characterized the same way (assuming
`LCTyped fs`). -/
theorem validate_lcOutput (fs : List (String × LCFn)) (ht : LCTyped fs) (cd : Bool) :
    Pipeline.validate cd (lcOutput fs) = .ok () ↔ (fs.map Prod.fst).Nodup :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallValidP.validate_lc fs ht cd

/-- The verdict on whatever production resolution returns, for typed `fs`. -/
theorem checkModule_lcFns (fs : List (String × LCFn)) (ht : LCTyped fs) (cd : Bool)
    {o : Target.Output} (ho : Resolve.module_ {} (multiLowered (lcFns fs)) = .ok o) :
    checkModule o.payload cd = .ok ↔ (fs.map Prod.fst).Nodup := by
  rw [resolve_lcFns fs fun p hp => ht.callsBelow hp] at ho
  cases ho
  exact checkModule_lcPayload fs ht cd

/-- **Typed functions with distinct export names resolve and validate.** -/
theorem resolve_validate_lcFns (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hn : (fs.map Prod.fst).Nodup) (cd : Bool) :
    Resolve.module_ {} (multiLowered (lcFns fs)) = .ok (lcOutput fs) ∧
      Pipeline.validate cd (lcOutput fs) = .ok () :=
  ⟨resolve_lcFns fs fun _ hp => ht.callsBelow hp, (validate_lcOutput fs ht cd).2 hn⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
