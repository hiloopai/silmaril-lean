module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesValid.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutput.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesValid

@[expose] public section

/-! # Wax's validator on the resolved `KTree` multi-function family

This is about **Wax's own target validator** `Validate.checkModule` (rule T5), which production
`Pipeline.toOutput` runs on the resolved payload before writing bytes, and about
`Pipeline.validate`. It is not about Core validity.

**The family.** `KTree` functions with direct calls (`KTrees`), lowered to `ktreesLowered fs`.
Production `Resolve.module_ {}` resolves that module (#9867/#9886). Function `i` has type
`(t_i, t_i) → t_i` and is exported as `fs[i].1`.

**Static requirements, stated explicitly** (`KTreeTyped`, `KTreesTyped`):
* **local indices:** a `param k` reads local `k < 2`, a parameter of the caller's type;
* **operand and result types:** every operand and result of a tree at width `t` is `t`;
* **callee signatures:** `call j` needs `ws[j]? = some t`, so the callee is a function of the
  caller's signature. A bound `j < fs.length` is **not** enough: it makes the module resolve,
  but the validator rejects a call from an `i32` function to an `i64` function. `Tests` checks
  this in the kernel;
* **exports:** the names must be distinct. Export indices are in range by construction.

`kTreeTyped_iff` shows that `KTreeTyped` is the existing decidable `callsOk`; `ktreesTyped_iff`
lifts this to the family, `KTreesTyped fs ↔ callsOk fs = true`.

**Results.** None has a fuel premise, a size bound or a validator-success premise.
* `resolve_ktreesLowered_typed`: typed trees resolve. Calls below the function count suffice
  for that.
* `checkModule_ktrees_iff`: **for typed trees, the verdict on the resolved payload is `ok`
  exactly when the export names are distinct**, for either value of the custom descriptors
  flag `cd`. The payload has no proposals, so no custom descriptors occur.
* `validate_ktrees_iff`: the same for production `Pipeline.validate`.
* `resolve_validate_ktrees`: typed trees with distinct export names resolve and validate.
* `checkDecls_multiPayload` and `checkTypes_multiPayload`: the family's declarations and type
  section, for **any** resolved bodies `R`. The declarations pass exactly when the export names
  are distinct, and the type section passes.

**Method.** `CompleteTail.checkModule_ok_iff_bodyB` characterizes the verdict by the
declarative judgement with bottom types (`BodyB`), since every body is in `fragF2T`. The proof
module types each tree's resolved code in `SeqB` by structural induction on the tree.

**Scoped subset.** No general converse is proved; the `bad` instance in `Tests` demonstrates
a bounded cross-width call resolves but fails validation. **Not here:** the
general `checkDecls`/module composition (the validator lane), the writer frame and `name`
section, and declared locals or structured bodies. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Validate

/-- `KTreeTyped` is the decidable `callsOk`. -/
theorem kTreeTyped_iff {ws : List Silmaril.Wasm.IntType} {t : Silmaril.Wasm.IntType}
    (c : KTree t) : KTreeTyped ws c ↔ c.callsOk ws = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesValidP.kTreeTyped_iff c

/-- The family-level judgement is the existing decidable `callsOk`. -/
theorem ktreesTyped_iff (fs : List (String × KFn)) : KTreesTyped fs ↔ callsOk fs = true := by
  simp [KTreesTyped, callsOk, kTreeTyped_iff]

/-- The family's type section is valid. -/
theorem checkTypes_multiPayload (fs : List (String × MFn)) (R : MFn → List Target.BInstr) :
    checkTypes (multiPayload fs R).types = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesValidP.checkTypes_m

/-- The family's declarations pass exactly when the export names are distinct. -/
theorem checkDecls_multiPayload (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (cd : Bool) :
    checkDecls (multiPayload fs R) (moduleCtx (multiPayload fs R) cd) = .ok () ↔
      (fs.map Prod.fst).Nodup :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesValidP.checkDecls_multi fs R cd

/-- Typed trees resolve. -/
theorem resolve_ktreesLowered_typed (fs : List (String × KFn)) (ht : KTreesTyped fs) :
    ∃ o, Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  ⟨_, Proofs.Wasm.Wax.Full.Decompile.Param.KTreesValidP.module_k fs ht⟩

/-- **The validator's verdict on the resolved payload**: for typed trees, `ok` exactly when the
export names are distinct. -/
theorem checkModule_ktrees_iff (fs : List (String × KFn)) (ht : KTreesTyped fs) (cd : Bool)
    {o : Target.Output} (ho : Resolve.module_ {} (ktreesLowered fs) = .ok o) :
    checkModule o.payload cd = .ok ↔ (fs.map Prod.fst).Nodup :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesValidP.checkModule_ktrees fs ht cd ho

/-- **Production validation** of the resolved output, characterized the same way. -/
theorem validate_ktrees_iff (fs : List (String × KFn)) (ht : KTreesTyped fs) (cd : Bool)
    {o : Target.Output} (ho : Resolve.module_ {} (ktreesLowered fs) = .ok o) :
    Pipeline.validate cd o = .ok () ↔ (fs.map Prod.fst).Nodup :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesValidP.validate_ktrees fs ht cd ho

/-- Typed trees with distinct export names resolve and validate. -/
theorem resolve_validate_ktrees (fs : List (String × KFn)) (ht : KTreesTyped fs)
    (hn : (fs.map Prod.fst).Nodup) (cd : Bool) :
    ∃ o, Resolve.module_ {} (ktreesLowered fs) = .ok o ∧ Pipeline.validate cd o = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesValidP.resolve_validate_k fs ht hn cd

end Silmaril.Wasm.Wax.Full.Decompile.Param
