module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTrees.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTree
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncExports

@[expose] public section

/-! # Proofs: production decompile of every mixed-width module of constant-tree functions

The structure is that of `ParamMany`, with each function's step taken from `ParamCTree`:

* **Module context.** The two-type section checks to the fixed `dts2`. Function `i`'s defined
  type is `dOf t` for its width. The module context `ctxOf fs` holds the whole list
  symbolically.
* **Per function** (proved once, for any list, width and tree):
  - the function check reduces to the body check in `bodyOf fs t`, the context with the two
    parameters of width `t`, which `checkSeq_ccode` closes;
  - the fold runs in the same context, and `foldSeq_ccode` closes it;
  - the field follows from `forest_cterm`, the function type of its type index, and its export
    attribute.
* **Exports:** `ParamFuncExports`, for the export list `expOf fs`.
* **Lists:** inductions over the function-type `mapM`, the check `allPairs`, the fold `mapM` and
  the field `mapM`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreesP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeP (checkInstr_binOp checkInstr_localGet)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports

/-- The fixed two-type section. -/
def types2 : List RecType := (ctreesMod []).types
def dts2 : List DefType := (defaultCheckers.types? {} types2).getD []
/-- The defined type of a width. -/
def dOf (t : IntType) : DefType := dts2.getD (tyNum t) default

theorem types_eq : defaultCheckers.types? {} types2 = some dts2 := by with_unfolding_all rfl

/-- The defined types of the functions, in order. -/
def fdts (fs : List (String × CFn)) : List DefType := fs.map fun p => dOf p.2.1

theorem type_cfn (f : CFn) : ({ types := dts2 } : Context).type? (cfnFunc f).type = some (dOf f.1) := by
  obtain ⟨t, c⟩ := f
  cases t <;> with_unfolding_all rfl

theorem fdts_eq (fs : List (String × CFn)) :
    (fs.map fun p => cfnFunc p.2).mapM (fun f => ({ types := dts2 } : Context).type? f.type) =
      some (fdts fs) := by
  induction fs with
  | nil => rfl
  | cons p ps ih => simp [List.mapM_cons, type_cfn, ih, fdts]

def ctxOf (fs : List (String × CFn)) : Context :=
  moduleCtx (ctreesMod fs) (moduleCtx' (ctreesMod fs) dts2 [] (fdts fs)) [] [] [] [] []

/-- The body context of a function of width `t`. -/
def bodyOf (fs : List (String × CFn)) (t : IntType) : Context :=
  (ctxOf fs).funcBody [Ty.num (.int t), Ty.num (.int t)] [Ty.num (.int t)] []

theorem bodyOf_loc (fs : List (String × CFn)) (t : IntType) (k : Fin 2) :
    (bodyOf fs t).locals[k.val]? = some ⟨.set, Ty.num (.int t)⟩ := by
  obtain ⟨k, hk⟩ := k
  match k, hk with
  | 0, _ => cases t <;> with_unfolding_all rfl
  | 1, _ => cases t <;> with_unfolding_all rfl

theorem exprC_bodyOf (fs : List (String × CFn)) (t : IntType) (c : CTree t) :
    exprC (bodyOf fs t) c.code [Ty.num (.int t)] = true := by
  have hres : resOk tyOkC (bodyOf fs t).toTypeCtx [Ty.num (.int t)] = true := by
    cases t <;> with_unfolding_all rfl
  have hlo : localsOk (bodyOf fs t) [] = true := by with_unfolding_all rfl
  have h := checkSeq_ccode (bodyOf fs t) t (bodyOf_loc fs t) hres hlo c [] (some [Ty.num (.int t)]) []
  rw [List.append_nil] at h
  unfold exprC checkExpr?
  rw [h]
  cases t <;> with_unfolding_all rfl

theorem funcCheck_cfn (fs : List (String × CFn)) (f : CFn) :
    funcCheck tyOkC exprC (ctxOf fs) (cfnFunc f) (dOf f.1) = true := by
  obtain ⟨t, c⟩ := f
  have h : funcCheck tyOkC exprC (ctxOf fs) (cfnFunc ⟨t, c⟩) (dOf t) =
      exprC (bodyOf fs t) c.code [Ty.num (.int t)] := by
    cases t <;> with_unfolding_all rfl
  rw [h]
  exact exprC_bodyOf fs t c

theorem allPairs_cfn (C : Context) (hC : ∀ f, funcCheck tyOkC exprC C (cfnFunc f) (dOf f.1) = true) :
    ∀ fs : List (String × CFn),
      allPairs (funcCheck tyOkC exprC C) (fs.map fun p => cfnFunc p.2) (fdts fs) = true
  | [] => rfl
  | p :: ps => by
    simp only [List.map_cons, fdts, allPairs, hC, Bool.true_and]
    exact allPairs_cfn C hC ps

theorem globals_nil (fs : List (String × CFn)) :
    defaultCheckers.globals? (moduleCtx' (ctreesMod fs) dts2 [] (fdts fs)) [] = some [] := by
  with_unfolding_all rfl

theorem funcs_len (fs : List (String × CFn)) : (ctxOf fs).funcs.length = fs.length := by
  simp [ctxOf, moduleCtx, moduleCtx', CExternType.funcs, fdts]

theorem validate_ctrees (fs : List (String × CFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) : (validate? (ctreesMod fs)).isSome := by
  have ht : (ctreesMod fs).types = types2 := rfl
  have hex : (ctreesMod fs).exports = expOf fs := rfl
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (exports_isSome_of fs (ctxOf fs) (funcs_len fs) hlen)
  have hfunc : defaultCheckers.func = funcCheck tyOkC exprC := rfl
  unfold validate? checkModule?
  have himp : (ctreesMod fs).imports = [] := rfl
  have hfuncs : (ctreesMod fs).funcs = fs.map fun p => cfnFunc p.2 := rfl
  have htags : (ctreesMod fs).tags = [] := rfl
  have hglob : (ctreesMod fs).globals = [] := rfl
  have htab : (ctreesMod fs).tables = [] := rfl
  have hmem : (ctreesMod fs).memories = [] := rfl
  have hdata : (ctreesMod fs).data = [] := rfl
  have helems : (ctreesMod fs).elems = [] := rfl
  have hstart : (ctreesMod fs).start = none := rfl
  have hctx : moduleCtx (ctreesMod fs) (moduleCtx' (ctreesMod fs) dts2 [] (fdts fs))
      [] [] [] [] [] = ctxOf fs := rfl
  simp only [ht, types_eq, Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil,
    Option.pure_def, hfuncs, fdts_eq, htags, htab, hmem, hdata, helems, hstart,
    List.map_nil, hfunc, List.all_nil, Option.all_none, allPairs, Bool.and_true, Bool.true_and]
  rw [hglob, globals_nil]
  simp only [Option.bind_some, hctx, allPairs_cfn (ctxOf fs) (funcCheck_cfn fs) fs, ite_true, hex,
    hxs, names_expOf, hnd]
  rfl

theorem funcState_cfn (fs : List (String × CFn)) (t : IntType) (c : CTree t) :
    Stack.funcState? (ctxOf fs) (cfnFunc ⟨t, c⟩) = some ⟨bodyOf fs t, [], false⟩ := by
  cases t <;> with_unfolding_all rfl

theorem foldFunc_cfn (fs : List (String × CFn)) (f : CFn) :
    Stack.foldFunc? (ctxOf fs) (cfnFunc f) = some [ctermOf f.2] := by
  obtain ⟨t, c⟩ := f
  have hf := foldSeq_ccode (bodyOf fs t) t (bodyOf_loc fs t) c [] [] []
  rw [List.append_nil] at hf
  simp only [Stack.foldFunc?, funcState_cfn, Option.map_some, Fold.fold]
  show (match Fold.foldSeq Stack.oracle ⟨bodyOf fs t, [], false⟩ [] (cfnFunc ⟨t, c⟩).body with
    | _ => _) = _
  rw [show (cfnFunc ⟨t, c⟩).body = c.code from rfl, hf]
  rfl

theorem mapM_foldFunc (C : Context) (hC : ∀ f, Stack.foldFunc? C (cfnFunc f) = some [ctermOf f.2]) :
    ∀ fs : List (String × CFn),
      (fs.map fun p => cfnFunc p.2).mapM (Stack.foldFunc? C) = some (fs.map fun p => [ctermOf p.2.2])
  | [] => rfl
  | p :: ps => by
    simp only [List.map_cons, List.mapM_cons, hC, mapM_foldFunc C hC ps]
    rfl

theorem moduleContext_ctrees (fs : List (String × CFn)) :
    Stack.moduleContext? (ctreesMod fs) = some (ctxOf fs) := by
  have ht : (ctreesMod fs).types = types2 := rfl
  have himp : (ctreesMod fs).imports = [] := rfl
  have hfuncs : (ctreesMod fs).funcs = fs.map fun p => cfnFunc p.2 := rfl
  have htags : (ctreesMod fs).tags = [] := rfl
  have hglob : (ctreesMod fs).globals = [] := rfl
  have htab : (ctreesMod fs).tables = [] := rfl
  have helems : (ctreesMod fs).elems = [] := rfl
  unfold Stack.moduleContext?
  simp only [ht, types_eq, Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil,
    Option.pure_def, hfuncs, fdts_eq, htags, htab, helems, List.map_nil]
  rw [hglob, globals_nil]
  rfl

theorem foldModule_ctrees (fs : List (String × CFn)) :
    Stack.foldModule? (ctreesMod fs) = some (fs.map fun p => [ctermOf p.2.2]) := by
  unfold Stack.foldModule?
  rw [moduleContext_ctrees]
  exact mapM_foldFunc (ctxOf fs) (foldFunc_cfn fs) fs

theorem funcField_ctrees (fs : List (String × CFn)) (hlen : fs.length < 2 ^ 32)
    (p : String × CFn) (i : Nat) (hpi : (p, i) ∈ fs.zipIdx) :
    Convert.funcField (ctreesMod fs) i (cfnFunc p.2) [ctermOf p.2.2] =
      .ok (ctreeFnField i p.2 p.1) := by
  have hexp := exportAttrs_of fs (ctreesMod fs) rfl hlen p i hpi
  have hstart : Convert.startAttrs (ctreesMod fs) i = [] := rfl
  obtain ⟨name, t, c⟩ := p
  have hty : Convert.funcTypeOf (ctreesMod fs) (cfnFunc ⟨t, c⟩).type =
      .ok ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩ := by
    cases t <;> with_unfolding_all rfl
  unfold Convert.funcField
  rw [hty, forest_cterm]
  simp only [hexp, hstart, List.append_nil]
  cases t <;> with_unfolding_all rfl

theorem funcs_ctrees (fs : List (String × CFn)) (hlen : fs.length < 2 ^ 32) :
    (((ctreesMod fs).funcs.zip (fs.map fun p => [ctermOf p.2.2])).zipIdx.mapM
      fun (x : (Func × List Fold.Term) × Nat) => Convert.funcField (ctreesMod fs) (0 + x.2) x.1.1 x.1.2) =
      .ok (fs.zipIdx.map fun (p, i) => ctreeFnField i p.2 p.1) := by
  have hz : (ctreesMod fs).funcs.zip (fs.map fun p => [ctermOf p.2.2]) =
      fs.map fun p => (cfnFunc p.2, [ctermOf p.2.2]) := by
    simp only [ctreesMod]
    exact List.zip_map'
  rw [hz, List.zipIdx_map, List.mapM_map]
  apply mapM_ok
  intro x hx
  obtain ⟨p, i⟩ := x
  simp only [Function.comp, Prod.map, id, Nat.zero_add]
  exact funcField_ctrees fs hlen p i hx

theorem decompile_ctrees (fs : List (String × CFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) :
    Convert.decompile (ctreesMod fs) = .ok (ctreesAst fs) := by
  obtain ⟨v, hv⟩ := Input.ofModule_ok_iff.mpr (validate?_isSome_iff.mp (validate_ctrees fs hlen hnd))
  have hnfi : (ctreesMod fs).importedFunctions = [] := rfl
  have himp : (ctreesMod fs).imports = [] := rfl
  have hglob : (ctreesMod fs).globals = [] := rfl
  have hstart : (ctreesMod fs).start = none := rfl
  have hfl : (ctreesMod fs).funcs.length = fs.length := by simp [ctreesMod]
  have hlow := loweredExports_of fs (ctreesMod fs) himp hglob hfl rfl hlen
  have htypes : (ctreesMod fs).types.zipIdx.mapM (fun (r, i) => Convert.typeField i r) =
      .ok [binTypeField .i32, binTypeField .i64] := by
    with_unfolding_all rfl
  have hmem : (ctreesMod fs).memories = [] := rfl
  have hempty : ((ctreesMod fs).tables.isEmpty &&
      (ctreesMod fs).data.isEmpty && (ctreesMod fs).elems.isEmpty &&
      (ctreesMod fs).tags.isEmpty) = true := rfl
  unfold Convert.decompile
  simp only [hv, foldModule_ctrees, hnfi, himp, hglob, hstart, List.length_nil, List.filter_nil,
    hlow, beq_self_eq_true, htypes, hempty,
    hmem, List.zipIdx_nil, List.map_nil, List.append_nil]
  simp only [bind, Except.bind, pure, Except.pure, List.foldlM_nil, List.mapM_nil]
  rw [funcs_ctrees fs hlen]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreesP
