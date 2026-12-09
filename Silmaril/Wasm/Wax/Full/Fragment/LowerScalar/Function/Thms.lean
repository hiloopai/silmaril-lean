module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Function.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Body.Thms
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarFunction

@[expose] public section

/-! # Scalar functions: the full sequencing law

The production elaborator on a function whose parameters and statements are in the scalar
subprofile. The body relates to its source expressions by `List.Forall₂ (StmtOf Γ) body es`.

* `countHoles_scalar`: a scalar statement has no holes, so `seqWith`'s hole and
  block-parameter paths are not taken.
* `elabChecked_scalar_settled`: in check position, with the production configuration, a scalar
  statement elaborates to the same `Settled` tree as in synthesis, changing only the store.
* `seqAt_scalar_settled`: **the sequencing law.** `Hooks.elabSeqAt` returns the trees of the
  statements, in order, each `Settled` for its source expression at the final store. The stack is
  exactly their result cells, the end is reachable, and the store is framed.
* `checkValues_settled`: the function's final check of its values against its result cells only
  reads the state, when the values are settled scalar cells and the targets are value types.
* `funcBody_scalar`, `elabFunc_scalar`: the whole function. `Elab.run` of a production function
  with scalar parameters `ps` and scalar statements returns trees `Settled` in order for the
  source expressions, at a store that frames `paramState ps`. With `settled_typedAs` this is
  `TypedAs` (`elabFunc_scalar_typedAs`).

The repeated-parameter-name premise of function entry (`localsAgree_entry`) is unchanged.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Elab

/-- A scalar statement has no holes. -/
theorem countHoles_scalar (l : Loc) {Γ : ScalarLocals} {e : Wax.Instr}
    {c : List Silmaril.Wasm.Instr} {k : Scalar} (he : scalarCode Γ e = some (c, k)) :
    countHoles (embedInstr l e) = 0 :=
  Proofs.Function.countHoles_scalar l he

/-- In check position, with the production configuration, a scalar statement elaborates to a
`Settled` tree, changing only the store. -/
theorem elabChecked_scalar_settled (fr : List (String × String × Bool)) (cd : Bool)
    (Γ : ScalarLocals) (l : Loc) {e : Wax.Instr} {c : List Silmaril.Wasm.Instr} {k : Scalar}
    (he : scalarCode Γ e = some (c, k)) {n : Nat} (hn : scalarDepth e < n) (t : IValType)
    (env : ModuleEnv) {σ σ' : State} {r : TypedInstr} (hP : EnvOk Γ σ)
    (h : elabCheckedAt (configWith fr cd) (n + 1) t (embedInstr l e) env σ = .ok (r, σ')) :
    ∃ S', σ' = { σ with store := S' } ∧ Settled S' Γ e r ∧ Frame σ.store S' :=
  Proofs.Function.elabChecked_scalar_settled fr cd Γ l he hn t env hP h

/-- **The sequencing law.** `elabSeqAt` on scalar statements returns their trees in order, each
`Settled` for its source expression at the final store. The stack is their cells, the end is
reachable, and the store is framed. -/
theorem seqAt_scalar_settled (fr : List (String × String × Bool)) (cd : Bool)
    (Γ : ScalarLocals) {body : List (Instr Loc)} {es : List Wax.Instr}
    (hR : List.Forall₂ (StmtOf Γ) body es) (single : Option IValType) (env : ModuleEnv)
    {σ σ' : State} {res : List TypedInstr × Array Cell × Bool} (hP : EnvOk Γ σ)
    (h : (mkHooks (configWith fr cd)).elabSeqAt single body env σ = .ok (res, σ')) :
    List.Forall₂ (fun e τ => Settled σ'.store Γ e τ) es res.1 ∧
      res.2.1.toList = res.1.flatMap (·.info.cells.toList) ∧ res.2.2 = true ∧
      Frame σ.store σ'.store :=
  Proofs.Function.seqAt_scalar_settled fr cd Γ hR single env hP h

/-- Checking settled scalar values against value-type targets only reads the state. -/
theorem checkValues_settled (hk : Hooks) (loc : Loc) (vals targets : Array Cell)
    (env : ModuleEnv) {σ σ' : State} {u : PUnit} (hv : ∀ v ∈ vals.toList, ∃ k, CellTy σ.store v k)
    (ht : ∀ t ∈ targets.toList, ∃ it, σ.store.get t = .valtype it)
    (h : checkValues hk loc vals targets env σ = .ok (u, σ')) : σ' = σ :=
  Proofs.Function.checkValues_settled hk loc vals targets env hv ht h

/-- The function body after parameter binding (`funcBody`), from a scope satisfying `EnvOk`. -/
theorem funcBody_scalar (fr : List (String × String × Bool)) (cd : Bool) (Γ : ScalarLocals)
    (results : List Wax.Full.ValType) {body : List (Instr Loc)} {es : List Wax.Instr}
    (hR : List.Forall₂ (StmtOf Γ) body es) (loc : Loc) (label : Option Label) (env : ModuleEnv)
    {σ σ' : State} {typed : List TypedInstr} (hP : EnvOk Γ σ)
    (h : funcBody (configWith fr cd) results body loc label env σ = .ok (typed, σ')) :
    List.Forall₂ (fun e τ => Settled σ'.store Γ e τ) es typed ∧ Frame σ.store σ'.store :=
  Proofs.Function.funcBody_scalar fr cd Γ results hR loc label env hP h

/-- **Scalar functions.** `Elab.run` of a production function with scalar parameters and scalar
statements returns trees `Settled` in order for the source expressions, at a store that frames
the parameters' entry store. -/
theorem elabFunc_scalar (fr : List (String × String × Bool)) (cd : Bool)
    (ps : List (Option Ident × Scalar)) (results : List Wax.Full.ValType) {body : List (Instr Loc)}
    {es : List Wax.Instr} (hR : List.Forall₂ (StmtOf (paramsΓ ps)) body es) (loc : Loc)
    (label : Option Label) (menv : ModuleEnv) {typed : List TypedInstr} {S : Store}
    (h : Elab.run menv (elabFuncWith (configWith fr cd) (toParams ps) results body loc label) =
      .ok (typed, S)) :
    List.Forall₂ (fun e τ => Settled S (paramsΓ ps) e τ) es typed ∧
      Frame (paramState ps).store S :=
  Proofs.Function.elabFunc_scalar fr cd ps results hR loc label menv h

/-- So every tree satisfies `TypedAs` for its source expression, under any type information. -/
theorem elabFunc_scalar_typedAs (fr : List (String × String × Bool)) (cd : Bool)
    (ps : List (Option Ident × Scalar)) (results : List Wax.Full.ValType) {body : List (Instr Loc)}
    {es : List Wax.Instr} (hR : List.Forall₂ (StmtOf (paramsΓ ps)) body es) (loc : Loc)
    (label : Option Label) (menv : ModuleEnv) {typed : List TypedInstr} {S : Store}
    (h : Elab.run menv (elabFuncWith (configWith fr cd) (toParams ps) results body loc label) =
      .ok (typed, S)) (info : TypeInfo) :
    List.Forall₂ (fun e τ => TypedAs ⟨S, info⟩ (paramsΓ ps) e τ) es typed :=
  (elabFunc_scalar fr cd ps results hR loc label menv h).1.imp
    fun _ _ hs => settled_typedAs info hs

end Silmaril.Wasm.Wax.Full.Fragment
