module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Many.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
public import Silmaril.Wasm.Wax.Full.Decompile.Stack.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncExports

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports

def manyTypes : List Silmaril.Wasm.RecType := [⟨[⟨true, [], .func ⟨[], [.num (.int .i32)]⟩⟩]⟩]
def dts0 : List DefType := (defaultCheckers.types? {} manyTypes).getD []
def d0 : DefType := dts0.headD default

theorem types_eq : defaultCheckers.types? {} manyTypes = some dts0 := by with_unfolding_all rfl

def ctxOf (fs : List (String × BitVec 32)) : Context :=
  moduleCtx (manyConstI32 fs) (moduleCtx' (manyConstI32 fs) dts0 [] (List.replicate fs.length d0))
    [] [] [] [] []

theorem funcCheck_ctxOf (fs : List (String × BitVec 32)) (b : BitVec 32) :
    funcCheck tyOkC exprC (ctxOf fs) (constFn b) d0 = true := by
  with_unfolding_all rfl

theorem globals_nil (fs : List (String × BitVec 32)) :
    defaultCheckers.globals? (moduleCtx' (manyConstI32 fs) dts0 [] (List.replicate fs.length d0)) [] =
      some [] := by
  with_unfolding_all rfl

theorem fdts_eq (fs : List (String × BitVec 32)) :
    (fs.map fun p => constFn p.2).mapM (fun f => ({ types := dts0 } : Context).type? f.type) =
      some (List.replicate fs.length d0) := by
  induction fs with
  | nil => rfl
  | cons p ps ih =>
    have h0 : ({ types := dts0 } : Context).type? (constFn p.2).type = some d0 := by
      with_unfolding_all rfl
    simp [List.mapM_cons, h0, ih, List.replicate_succ]

theorem allPairs_funcs (C : Context) (hC : ∀ b, funcCheck tyOkC exprC C (constFn b) d0 = true) :
    ∀ fs : List (String × BitVec 32),
      allPairs (funcCheck tyOkC exprC C) (fs.map fun p => constFn p.2) (List.replicate fs.length d0) = true
  | [] => rfl
  | p :: ps => by
    simp only [List.map_cons, List.length_cons, List.replicate_succ, allPairs, hC, Bool.true_and]
    exact allPairs_funcs C hC ps

theorem validate_many (fs : List (String × BitVec 32)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) : (validate? (manyConstI32 fs)).isSome := by
  have ht : (manyConstI32 fs).types = manyTypes := rfl
  have hex : (manyConstI32 fs).exports = expOf fs := rfl
  have hfl : (ctxOf fs).funcs.length = fs.length := by
    simp [ctxOf, moduleCtx, moduleCtx', CExternType.funcs]
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (exports_isSome_of fs (ctxOf fs) hfl hlen)
  have hfunc : defaultCheckers.func = funcCheck tyOkC exprC := rfl
  unfold validate? checkModule?
  have himp : (manyConstI32 fs).imports = [] := rfl
  have hfuncs : (manyConstI32 fs).funcs = fs.map fun p => constFn p.2 := rfl
  have htags : (manyConstI32 fs).tags = [] := rfl
  have hglob : (manyConstI32 fs).globals = [] := rfl
  have htab : (manyConstI32 fs).tables = [] := rfl
  have hmem : (manyConstI32 fs).memories = [] := rfl
  have hdata : (manyConstI32 fs).data = [] := rfl
  have helems : (manyConstI32 fs).elems = [] := rfl
  have hstart : (manyConstI32 fs).start = none := rfl
  have hctx : moduleCtx (manyConstI32 fs) (moduleCtx' (manyConstI32 fs) dts0 [] (List.replicate fs.length d0))
      [] [] [] [] [] = ctxOf fs := rfl
  simp only [ht, types_eq, Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil,
    Option.pure_def, hfuncs, fdts_eq, htags, htab, hmem, hdata, helems, hstart,
    List.map_nil, hfunc, List.all_nil, Option.all_none, allPairs, Bool.and_true, Bool.true_and]
  rw [hglob, globals_nil]
  simp only [Option.bind_some, hctx, allPairs_funcs (ctxOf fs) (funcCheck_ctxOf fs) fs, ite_true, hex,
    hxs, names_expOf, hnd]
  rfl

open Silmaril.Wasm.Wax.Full.Decompile in
/-- The folded body of a constant function. -/
def constTree (b : BitVec 32) : List Fold.Term := [.node (Fold.head (.intConst .i32 b)) 0 [] []]

open Silmaril.Wasm.Wax.Full.Decompile in
theorem foldFunc_ctxOf (fs : List (String × BitVec 32)) (b : BitVec 32) :
    Stack.foldFunc? (ctxOf fs) (constFn b) = some (constTree b) := by
  with_unfolding_all rfl

open Silmaril.Wasm.Wax.Full.Decompile in
theorem mapM_foldFunc (C : Context) (hC : ∀ b, Stack.foldFunc? C (constFn b) = some (constTree b)) :
    ∀ fs : List (String × BitVec 32),
      (fs.map fun p => constFn p.2).mapM (Stack.foldFunc? C) = some (fs.map fun p => constTree p.2)
  | [] => rfl
  | p :: ps => by
    simp only [List.map_cons, List.mapM_cons, hC, mapM_foldFunc C hC ps]
    rfl

open Silmaril.Wasm.Wax.Full.Decompile in
theorem moduleContext_many (fs : List (String × BitVec 32)) :
    Stack.moduleContext? (manyConstI32 fs) = some (ctxOf fs) := by
  have ht : (manyConstI32 fs).types = manyTypes := rfl
  have himp : (manyConstI32 fs).imports = [] := rfl
  have hfuncs : (manyConstI32 fs).funcs = fs.map fun p => constFn p.2 := rfl
  have htags : (manyConstI32 fs).tags = [] := rfl
  have hglob : (manyConstI32 fs).globals = [] := rfl
  have htab : (manyConstI32 fs).tables = [] := rfl
  have helems : (manyConstI32 fs).elems = [] := rfl
  unfold Stack.moduleContext?
  simp only [ht, types_eq, Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil,
    Option.pure_def, hfuncs, fdts_eq, htags, htab, helems, List.map_nil]
  rw [hglob, globals_nil]
  rfl

open Silmaril.Wasm.Wax.Full.Decompile in
theorem foldModule_many (fs : List (String × BitVec 32)) :
    Stack.foldModule? (manyConstI32 fs) = some (fs.map fun p => constTree p.2) := by
  unfold Stack.foldModule?
  rw [moduleContext_many]
  exact mapM_foldFunc (ctxOf fs) (foldFunc_ctxOf fs) fs

open Silmaril.Wasm.Wax.Full.Decompile in
theorem funcField_many (fs : List (String × BitVec 32)) (hlen : fs.length < 2 ^ 32)
    (p : String × BitVec 32) (i : Nat) (hpi : (p, i) ∈ fs.zipIdx) :
    Convert.funcField (manyConstI32 fs) i (constFn p.2) (constTree p.2) =
      .ok (constFnField i (Convert.intLit .i32 p.2) p.1) := by
  have hexp := exportAttrs_of fs (manyConstI32 fs) rfl hlen p i hpi
  have hstart : Convert.startAttrs (manyConstI32 fs) i = [] := rfl
  have hty : Convert.funcTypeOf (manyConstI32 fs) (constFn p.2).type = .ok ⟨[], [.num (.int .i32)]⟩ := by
    with_unfolding_all rfl
  have hfor : Convert.forest (manyConstI32 fs).typeDefinitions 1 (constTree p.2) =
      .ok ([Convert.intLit .i32 p.2], []) := by
    with_unfolding_all rfl
  unfold Convert.funcField
  rw [hty, hfor]
  simp only [hexp, hstart, List.append_nil]
  with_unfolding_all rfl

open Silmaril.Wasm.Wax.Full.Decompile in
theorem funcs_many (fs : List (String × BitVec 32)) (hlen : fs.length < 2 ^ 32) :
    (((manyConstI32 fs).funcs.zip (fs.map fun p => constTree p.2)).zipIdx.mapM
      fun (x : (Func × List Fold.Term) × Nat) => Convert.funcField (manyConstI32 fs) (0 + x.2) x.1.1 x.1.2) =
      .ok (fs.zipIdx.map fun (p, i) => constFnField i (Convert.intLit .i32 p.2) p.1) := by
  have hz : (manyConstI32 fs).funcs.zip (fs.map fun p => constTree p.2) =
      fs.map fun p => (constFn p.2, constTree p.2) := by
    simp only [manyConstI32]
    exact List.zip_map'
  rw [hz, List.zipIdx_map, List.mapM_map]
  apply mapM_ok
  intro x hx
  obtain ⟨p, i⟩ := x
  simp only [Function.comp, Prod.map, id, Nat.zero_add]
  exact funcField_many fs hlen p i hx

open Silmaril.Wasm.Wax.Full.Decompile in
theorem decompile_many (fs : List (String × BitVec 32)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) :
    Convert.decompile (manyConstI32 fs) = .ok (manyConstAst fs) := by
  obtain ⟨v, hv⟩ := Input.ofModule_ok_iff.mpr (validate?_isSome_iff.mp (validate_many fs hlen hnd))
  have hnfi : (manyConstI32 fs).importedFunctions = [] := rfl
  have himp : (manyConstI32 fs).imports = [] := rfl
  have hglob : (manyConstI32 fs).globals = [] := rfl
  have hstart : (manyConstI32 fs).start = none := rfl
  have htypes : (manyConstI32 fs).types.zipIdx.mapM (fun (r, i) => Convert.typeField i r) =
      .ok [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
        (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : Silmaril.Wasm.Wax.Full.SubType))])] := by
    with_unfolding_all rfl
  have hmem : (manyConstI32 fs).memories = [] := rfl
  have hempty : ((manyConstI32 fs).tables.isEmpty &&
      (manyConstI32 fs).data.isEmpty && (manyConstI32 fs).elems.isEmpty &&
      (manyConstI32 fs).tags.isEmpty) = true := rfl
  unfold Convert.decompile
  simp only [hv, foldModule_many, hnfi, himp, hglob, hstart, List.length_nil, List.filter_nil,
    loweredExports_of fs (manyConstI32 fs) himp hglob (by simp [manyConstI32]) rfl hlen,
    beq_self_eq_true, htypes, hempty,
    hmem, List.zipIdx_nil, List.map_nil, List.append_nil]
  simp only [bind, Except.bind, pure, Except.pure, List.foldlM_nil, List.mapM_nil]
  rw [funcs_many fs hlen]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
