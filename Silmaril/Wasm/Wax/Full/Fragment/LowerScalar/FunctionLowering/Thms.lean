module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.FunctionLowering.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Function.Thms
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarFunctionLowering

@[expose] public section

/-! # Lowering commutation for scalar functions

A function whose parameters `ps` and statements `es` are in the scalar subprofile. The fragment
and the full pipeline agree on its body code.

* **Fragment.** `frag_stmts_scalar`: `Wax.Elab.stmts` on scalar statements emits their codes
  concatenated, typed by their scalar types, and is not polymorphic.
* **Full lowering.** `lower_body_scalar`: `Lower.lowerWith` over typing-agreeing trees, from a
  state satisfying `LocalsAgree`, keeps the state and emits code that resolves to the
  concatenation.
* `scalar_function_lowering_commutes`: the production full elaborator (`elabFunc_scalar`),
  followed by the lowering of its trees from `lowerEntry` (the state `Lower.lowerFuncWith` uses,
  `lowerFuncWith_eq`), resolves to the fragment's body code.
* **Parameter names.** `localsAgree_entry` needs distinct, unreserved names.
  `paramNames_nodup_of_check` derives distinctness from #8031's `Lower.Check.checkUniqueParams`,
  which `Lower.lowerModule` runs on every signature. Unreserved names remain a hypothesis.

Explicit hypotheses: scalar statements with fuel (`StmtOf`, and the fragment's fuel bound), that
the full elaboration succeeds, and the resolver's local space (`hloc`, `hex`).
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Elab

/-- #8031's check makes the parameter names distinct. -/
theorem paramNames_nodup_of_check (ps : List (Option Ident × Scalar)) (sign : Wax.Full.FuncType)
    (hs : sign.params.map (·.desc.1) = ps.map (·.1))
    (h : Lower.Check.checkUniqueParams sign = .ok ()) : (paramNames ps).Nodup :=
  Proofs.FunctionLowering.paramNames_nodup_of_check ps sign hs h

/-- The fragment's statement list on scalar statements: their codes, concatenated. -/
theorem frag_stmts_scalar {Γ : ScalarLocals} {ctx : Wax.Elab.FCtx} (env : Wax.Elab.Env)
    (hv : VarsAgree Γ ctx) {es : List Wax.Instr} {cks : List (List Silmaril.Wasm.Instr × Scalar)}
    (hc : List.Forall₂ (fun e ck => scalarCode Γ e = some ck) es cks) (fuel : Nat)
    (hl : es.length < fuel) (hf : ∀ e ∈ es, scalarDepth e + es.length + 1 < fuel)
    (exp : Option (List Silmaril.Wasm.ValType)) (st : Wax.Elab.St) :
    ((Wax.Elab.stmts fuel ctx es exp).run env).run st =
      .ok (((cks.map (·.1)).flatten, cks.map (·.2.core), false), st) :=
  Proofs.FunctionLowering.frag_stmts_scalar env hv hc fuel hl hf exp st

/-- The full lowering of typing-agreeing scalar trees resolves to the concatenated code. -/
theorem lower_body_scalar (lanes : List Lower.LowerLane) (T : Typing) {Γ : ScalarLocals}
    (renv : Resolve.Env) (ls : Resolve.Labels) {s : Lower.LState} (hl : LocalsAgree Γ s renv)
    {es : List Wax.Instr} {typed : List TypedInstr} (ht : List.Forall₂ (TypedAs T Γ) es typed)
    {cks : List (List Silmaril.Wasm.Instr × Scalar)}
    (hc : List.Forall₂ (fun e ck => scalarCode Γ e = some ck) es cks)
    (hd : ∀ e ∈ es, scalarDepth e < Lower.dispatchFuel) :
    ∃ codes, ((typed.mapM (Lower.lowerWith lanes)).run T).run s = .ok (codes, s) ∧
      codeCore renv ls codes.flatten = some (cks.map (·.1)).flatten :=
  Proofs.FunctionLowering.lower_body_scalar lanes T renv ls hl ht hc hd

/-- **Lowering commutation for scalar functions.**
* The fragment elaborates the body to the concatenated code.
* The production full elaborator elaborates the function to trees whose lowering, from the
  state `lowerFuncWith` uses, resolves to the same code under any type information. -/
theorem scalar_function_lowering_commutes (fr : List (String × String × Bool)) (cd : Bool)
    (lanes : List Lower.LowerLane) (ps : List (Option Ident × Scalar))
    (results : List Wax.Full.ValType) {body : List (Instr Loc)} {es : List Wax.Instr}
    {cks : List (List Silmaril.Wasm.Instr × Scalar)}
    (hR : List.Forall₂ (StmtOf (paramsΓ ps)) body es)
    (hc : List.Forall₂ (fun e ck => scalarCode (paramsΓ ps) e = some ck) es cks)
    -- The fragment's function context and fuel.
    (env : Wax.Elab.Env) (ctx : Wax.Elab.FCtx)
    (hvars : ctx.vars = fragParamVars (ps.map (·.1.map (·.desc))) (ps.map (·.2.core)))
    (fuel : Nat) (hl : es.length < fuel) (hf : ∀ e ∈ es, scalarDepth e + es.length + 1 < fuel)
    (exp : Option (List Silmaril.Wasm.ValType)) (st : Wax.Elab.St)
    -- The full elaboration.
    (loc : Loc) (label : Option Label) (menv : ModuleEnv) {typed : List TypedInstr} {S : Store}
    (h : Elab.run menv (elabFuncWith (configWith fr cd) (toParams ps) results body loc label) =
      .ok (typed, S))
    -- The lowering's signature and the resolver's local space.
    (sps : List (Located (Option Ident × Wax.Full.ValType)))
    (hs : sps.map (·.desc.1) = ps.map (·.1)) (hnd : (paramNames ps).Nodup)
    (hres : ∀ x ∈ paramNames ps, x ∉ Lower.reservedWords) (renv : Resolve.Env)
    (extra : List (Option String))
    (hloc : renv.locals = ((sps.map fun p => p.desc.1.map (·.desc)) ++ extra).toArray)
    (hex : ∀ x ∈ paramNames ps, some x ∉ extra) (ls : Resolve.Labels) (info : TypeInfo) :
    ((Wax.Elab.stmts fuel ctx es exp).run env).run st =
        .ok (((cks.map (·.1)).flatten, cks.map (·.2.core), false), st) ∧
      ∃ codes, ((typed.mapM (Lower.lowerWith lanes)).run ⟨S, info⟩).run (lowerEntry label sps) =
          .ok (codes, lowerEntry label sps) ∧
        codeCore renv ls codes.flatten = some (cks.map (·.1)).flatten :=
  ⟨frag_stmts_scalar env (varsAgree_entry ps ctx hvars) hc fuel hl hf exp st,
    Proofs.FunctionLowering.scalar_function_commutes fr cd lanes ps results hR hc loc label menv h
      sps hs hnd hres renv extra hloc hex ls info⟩

end Silmaril.Wasm.Wax.Full.Fragment
