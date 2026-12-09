module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Thms
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Checked.Thms
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarBody

@[expose] public section

/-! # Scalar function bodies

This composes function entry (`Fragment.LowerScalar.Entry`) with check position
(`Fragment.LowerScalar.Checked`) through the production function setup.

* `resolveValType_state`: resolving a value type only reads the module environment.
* `funcBody_body`: whenever `funcBody` succeeds, it ran the body's statement sequence
  (`Hooks.elabSeqAt`) from a state that keeps the scope invariant `P` and frames the entry
  store. The result cells, `returns` and the body label are set up in between.
* `elabFunc_scalar_body`: `Elab.run` of a production function (`Elab.configWith`) with scalar
  parameters and scalar statements. The body's statement sequence runs from a state satisfying
  `EnvOk (paramsΓ ps)`, and the parameters' settled types survive to its end.

**Not covered here:** the final check of the body's values against the results (`checkValues`).
It is proved, with the relation of `seqWith`'s result list to the statements, in
`Fragment.LowerScalar.Function` (`elabFunc_scalar`).
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Elab

/-- Resolving a value type only reads the module environment. -/
theorem resolveValType_state (loc : Loc) (t : Wax.Full.ValType) (env : ModuleEnv)
    {σ σ' : State} {r : IValType} (h : resolveValType loc t env σ = .ok (r, σ')) : σ' = σ :=
  Proofs.Body.resolveValType_state loc t env h

/-- **The function prelude.** Whenever `funcBody` succeeds, it elaborated the body's statement
sequence from a state that keeps `P` and frames the entry store. -/
theorem funcBody_body (cfg : Config) (results : List Wax.Full.ValType) (body : List (Instr Loc))
    (loc : Loc) (label : Option Label) (P : State → Prop)
    (hPmod : ∀ σ σ' : State, σ'.store = σ.store → σ'.locals = σ.locals →
      σ'.uninit = σ.uninit → P σ → P σ')
    (hPframe : ∀ (σ : State) (S' : Store), P σ → Frame σ.store S' → P { σ with store := S' })
    (env : ModuleEnv) {σ σ' : State} {r : List TypedInstr} (hP : P σ)
    (h : funcBody cfg results body loc label env σ = .ok (r, σ')) :
    ∃ single σb res σa, P σb ∧ Frame σ.store σb.store ∧
      (mkHooks cfg).elabSeqAt single body env σb = .ok (res, σa) :=
  Proofs.Body.funcBody_body cfg results body loc label P hPmod hPframe env hP h

/-- **Scalar function bodies.** Elaborating a function with scalar parameters and scalar
statements, with the production configuration: the body's statement sequence runs from a state
satisfying `EnvOk (paramsΓ ps)` that frames `paramState ps`. The parameters' settled types
survive to the end of the sequence. -/
theorem elabFunc_scalar_body (fr : List (String × String × Bool)) (cd : Bool)
    (ps : List (Option Ident × Scalar)) (results : List Wax.Full.ValType) (body : List (Instr Loc))
    (loc : Loc) (label : Option Label) (menv : ModuleEnv) {typed : List TypedInstr} {S : Store}
    (hbody : ∀ j ∈ body, CheckedScalarStmt (paramsΓ ps) j)
    (h : Elab.run menv (elabFuncWith (configWith fr cd) (toParams ps) results body loc label) =
      .ok (typed, S)) :
    ∃ single σb res σa, EnvOk (paramsΓ ps) σb ∧ Frame (paramState ps).store σb.store ∧
      (mkHooks (configWith fr cd)).elabSeqAt single body menv σb = .ok (res, σa) ∧
      Frame (paramState ps).store σa.store :=
  Proofs.Body.elabFunc_scalar_body fr cd ps results body loc label menv hbody h

end Silmaril.Wasm.Wax.Full.Fragment
