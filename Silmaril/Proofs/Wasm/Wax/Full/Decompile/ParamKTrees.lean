module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamReify
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTrees

@[expose] public section

/-! # Proofs: production decompile of every constant-tree module with direct calls

The module-level structure is that of `ParamCTrees`: the fixed two-type section `dts2`, the
context of the containing module `ctxOf fs`, the function loop, and the shared export
bookkeeping. The bodies are handled through `Reifies`, in the actual body context `bodyOf fs t`
of the containing module:

* `bodyOf_func`: in that context, function `j` has the defined type `dOf w` of its width `w`, and
  `funcOfDef_dOf` unfolds it to the parameters `[w, w]` and the result `w`;
* `reifies_ktree`: by induction on the tree, with leaves from `reifies_ctree`, operators from
  `reifies_bin`, and calls from `reifies_call`. A call's target lookup uses `callsOk`;
* validation, fold and fields then follow from `Reifies.check`, `fold_body` and `forest_body`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreesP (types2 dts2 dOf types_eq)

/-- The defined types of the functions, in order. -/
def fdts (fs : List (String × KFn)) : List DefType := fs.map fun p => dOf p.2.1

theorem type_kfn (f : KFn) : ({ types := dts2 } : Context).type? (kfnFunc f).type = some (dOf f.1) := by
  obtain ⟨t, c⟩ := f
  cases t <;> with_unfolding_all rfl

theorem fdts_eq (fs : List (String × KFn)) :
    (fs.map fun p => kfnFunc p.2).mapM (fun f => ({ types := dts2 } : Context).type? f.type) =
      some (fdts fs) := by
  induction fs with
  | nil => rfl
  | cons p ps ih => simp [List.mapM_cons, type_kfn, ih, fdts]

def ctxOf (fs : List (String × KFn)) : Context :=
  moduleCtx (ktreesMod fs) (moduleCtx' (ktreesMod fs) dts2 [] (fdts fs)) [] [] [] [] []

/-- The body context of a function of width `t` in the containing module. -/
def bodyOf (fs : List (String × KFn)) (t : IntType) : Context :=
  (ctxOf fs).funcBody [Ty.num (.int t), Ty.num (.int t)] [Ty.num (.int t)] []

theorem bodyOf_loc (fs : List (String × KFn)) (t : IntType) (k : Fin 2) :
    (bodyOf fs t).locals[k.val]? = some ⟨.set, Ty.num (.int t)⟩ := by
  obtain ⟨k, hk⟩ := k
  match k, hk with
  | 0, _ => cases t <;> with_unfolding_all rfl
  | 1, _ => cases t <;> with_unfolding_all rfl

theorem bodyOf_funcs (fs : List (String × KFn)) (t : IntType) : (bodyOf fs t).funcs = fdts fs := by
  simp [bodyOf, ctxOf, moduleCtx, moduleCtx', Context.funcBody, CExternType.funcs]

/-- **The actual function entry**: in the body context, function `j` has its width's type. -/
theorem bodyOf_func (fs : List (String × KFn)) (t : IntType) (j : Nat) (w : IntType)
    (hj : (fs.map fun q => q.2.1)[j]? = some w) : (bodyOf fs t).funcs[j]? = some (dOf w) := by
  rw [bodyOf_funcs, fdts, List.getElem?_map]
  rw [List.getElem?_map] at hj
  cases h : fs[j]? with
  | none => rw [h] at hj; cases hj
  | some q => rw [h] at hj; cases hj; rfl

theorem funcOfDef_dOf (w : IntType) : ∃ ps rs : Ty (.list .val), funcOfDef? (dOf w) = some (ps, rs) ∧
    ps.toList = [Ty.num (.int w), Ty.num (.int w)] ∧ rs.toList = [Ty.num (.int w)] := by
  cases w <;> exact ⟨_, _, by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

theorem idx_toNat (j : Nat) (h : j < 2 ^ 32) : (⟨Convert.idx j⟩ : Idx .func).toNat = j := by
  simp only [Convert.idx, Idx.toNat]
  exact Nat.mod_eq_of_lt h

theorem reifies_ktree (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32) (t : IntType) :
    ∀ c : KTree t, c.callsOk (fs.map fun q => q.2.1) = true →
      Reifies (bodyOf fs t) c.code (.int t) c.term c.wax
  | .param k, _ => reifies_ctree (bodyOf fs t) t (bodyOf_loc fs t) (.param k)
  | .lit b, _ => reifies_ctree (bodyOf fs t) t (bodyOf_loc fs t) (.lit b)
  | .bin o a b, h => by
    simp only [KTree.callsOk, Bool.and_eq_true] at h
    exact reifies_bin o (reifies_ktree fs hlen t a h.1) (reifies_ktree fs hlen t b h.2)
  | .call j a b, h => by
    simp only [KTree.callsOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hj, ha⟩, hb⟩ := h
    have hjl : j < 2 ^ 32 := by
      have hl : j < (fs.map fun q => q.2.1).length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hj
        cases hj
      rw [List.length_map] at hl
      omega
    obtain ⟨ps, rs, hd, hps, hrs⟩ := funcOfDef_dOf t
    let ra : Reified (bodyOf fs t) := ⟨a.code, .int t, a.term, a.wax, reifies_ktree fs hlen t a ha⟩
    let rb : Reified (bodyOf fs t) := ⟨b.code, .int t, b.term, b.wax, reifies_ktree fs hlen t b hb⟩
    have hf : (bodyOf fs t).funcs[(⟨Convert.idx j⟩ : Idx .func).toNat]? = some (dOf t) := by
      rw [idx_toNat j hjl]; exact bodyOf_func fs t j t hj
    have h := reifies_call (bodyOf fs t) ⟨Convert.idx j⟩ (dOf t) ps rs (.int t) hf hd [ra, rb]
      (by rw [hps]; rfl) hrs
    have hcode : callCode ⟨Convert.idx j⟩ [ra, rb] = (KTree.call j a b).code := by
      simp [callCode, KTree.code, ra, rb]
    have hterm : callTerm ⟨Convert.idx j⟩ [ra, rb] = (KTree.call j a b).term := rfl
    have hwax : reifiedCallWax ⟨Convert.idx j⟩ [ra, rb] = (KTree.call j a b).wax := by
      simp only [reifiedCallWax, KTree.wax, List.map_cons, List.map_nil, ra, rb]
      show Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName
        (⟨Convert.idx j⟩ : Idx .func).toNat)))) _) = _
      rw [idx_toNat j hjl]
    rw [hcode, hterm, hwax] at h
    exact h

theorem callsOk_mem (fs : List (String × KFn)) (h : callsOk fs = true) (p : String × KFn)
    (hp : p ∈ fs) : p.2.2.callsOk (fs.map fun q => q.2.1) = true := by
  unfold callsOk at h
  exact List.all_eq_true.mp h p hp

/-! ## Validation -/

theorem exprC_body (fs : List (String × KFn)) (t : IntType) (code : List Instr) (x : Fold.Term)
    (w : Wax.Full.Instr Wax.Full.Loc) (h : Reifies (bodyOf fs t) code (.int t) x w) :
    exprC (bodyOf fs t) code [Ty.num (.int t)] = true := by
  have hc := h.check [] (some [Ty.num (.int t)]) []
  rw [List.append_nil] at hc
  unfold exprC checkExpr?
  rw [hc]
  cases t <;> with_unfolding_all rfl

theorem funcCheck_kfn (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32) (f : KFn)
    (hc : f.2.callsOk (fs.map fun q => q.2.1) = true) :
    funcCheck tyOkC exprC (ctxOf fs) (kfnFunc f) (dOf f.1) = true := by
  obtain ⟨t, c⟩ := f
  have h : funcCheck tyOkC exprC (ctxOf fs) (kfnFunc ⟨t, c⟩) (dOf t) =
      exprC (bodyOf fs t) c.code [Ty.num (.int t)] := by
    cases t <;> with_unfolding_all rfl
  rw [h]
  exact exprC_body fs t _ _ _ (reifies_ktree fs hlen t c hc)

theorem allPairs_kfn (C : Context) : ∀ (l : List (String × KFn)),
    (∀ p ∈ l, funcCheck tyOkC exprC C (kfnFunc p.2) (dOf p.2.1) = true) →
      allPairs (funcCheck tyOkC exprC C) (l.map fun p => kfnFunc p.2) (fdts l) = true
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.map_cons, fdts, allPairs, h p List.mem_cons_self, Bool.true_and]
    exact allPairs_kfn C ps fun q hq => h q (List.mem_cons_of_mem p hq)

theorem globals_nil (fs : List (String × KFn)) :
    defaultCheckers.globals? (moduleCtx' (ktreesMod fs) dts2 [] (fdts fs)) [] = some [] := by
  with_unfolding_all rfl

theorem funcs_len (fs : List (String × KFn)) : (ctxOf fs).funcs.length = fs.length := by
  simp [ctxOf, moduleCtx, moduleCtx', CExternType.funcs, fdts]

theorem validate_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    (validate? (ktreesMod fs)).isSome := by
  have ht : (ktreesMod fs).types = types2 := rfl
  have hex : (ktreesMod fs).exports = expOf fs := rfl
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (exports_isSome_of fs (ctxOf fs) (funcs_len fs) hlen)
  have hfunc : defaultCheckers.func = funcCheck tyOkC exprC := rfl
  unfold validate? checkModule?
  have himp : (ktreesMod fs).imports = [] := rfl
  have hfuncs : (ktreesMod fs).funcs = fs.map fun p => kfnFunc p.2 := rfl
  have htags : (ktreesMod fs).tags = [] := rfl
  have hglob : (ktreesMod fs).globals = [] := rfl
  have htab : (ktreesMod fs).tables = [] := rfl
  have hmem : (ktreesMod fs).memories = [] := rfl
  have hdata : (ktreesMod fs).data = [] := rfl
  have helems : (ktreesMod fs).elems = [] := rfl
  have hstart : (ktreesMod fs).start = none := rfl
  have hctx : moduleCtx (ktreesMod fs) (moduleCtx' (ktreesMod fs) dts2 [] (fdts fs))
      [] [] [] [] [] = ctxOf fs := rfl
  have hall := allPairs_kfn (ctxOf fs) fs fun p hp =>
    funcCheck_kfn fs hlen p.2 (callsOk_mem fs hcalls p hp)
  simp only [ht, types_eq, Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil,
    Option.pure_def, hfuncs, fdts_eq, htags, htab, hmem, hdata, helems, hstart,
    List.map_nil, hfunc, List.all_nil, Option.all_none, allPairs, Bool.and_true, Bool.true_and]
  rw [hglob, globals_nil]
  simp only [Option.bind_some, hctx, hall, ite_true, hex, hxs, names_expOf, hnd]
  rfl

/-! ## Fold and conversion -/

theorem funcState_kfn (fs : List (String × KFn)) (t : IntType) (c : KTree t) :
    Stack.funcState? (ctxOf fs) (kfnFunc ⟨t, c⟩) = some ⟨bodyOf fs t, [], false⟩ := by
  cases t <;> with_unfolding_all rfl

theorem foldFunc_kfn (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32) (f : KFn)
    (hc : f.2.callsOk (fs.map fun q => q.2.1) = true) :
    Stack.foldFunc? (ctxOf fs) (kfnFunc f) = some [f.2.term] := by
  obtain ⟨t, c⟩ := f
  have hf := fold_body (reifies_ktree fs hlen t c hc)
  simp only [Stack.foldFunc?, funcState_kfn, Option.map_some, Fold.fold]
  show (match Fold.foldSeq Stack.oracle ⟨bodyOf fs t, [], false⟩ [] (kfnFunc ⟨t, c⟩).body with
    | _ => _) = _
  rw [show (kfnFunc ⟨t, c⟩).body = c.code from rfl, hf]
  rfl

theorem mapM_foldFunc (C : Context) : ∀ (l : List (String × KFn)),
    (∀ p ∈ l, Stack.foldFunc? C (kfnFunc p.2) = some [p.2.2.term]) →
      (l.map fun p => kfnFunc p.2).mapM (Stack.foldFunc? C) = some (l.map fun p => [p.2.2.term])
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.map_cons, List.mapM_cons, h p List.mem_cons_self,
      mapM_foldFunc C ps fun q hq => h q (List.mem_cons_of_mem p hq)]
    rfl

theorem moduleContext_ktrees (fs : List (String × KFn)) :
    Stack.moduleContext? (ktreesMod fs) = some (ctxOf fs) := by
  have ht : (ktreesMod fs).types = types2 := rfl
  have himp : (ktreesMod fs).imports = [] := rfl
  have hfuncs : (ktreesMod fs).funcs = fs.map fun p => kfnFunc p.2 := rfl
  have htags : (ktreesMod fs).tags = [] := rfl
  have hglob : (ktreesMod fs).globals = [] := rfl
  have htab : (ktreesMod fs).tables = [] := rfl
  have helems : (ktreesMod fs).elems = [] := rfl
  unfold Stack.moduleContext?
  simp only [ht, types_eq, Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil,
    Option.pure_def, hfuncs, fdts_eq, htags, htab, helems, List.map_nil]
  rw [hglob, globals_nil]
  rfl

theorem foldModule_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) :
    Stack.foldModule? (ktreesMod fs) = some (fs.map fun p => [p.2.2.term]) := by
  unfold Stack.foldModule?
  rw [moduleContext_ktrees]
  exact mapM_foldFunc (ctxOf fs) fs fun p hp =>
    foldFunc_kfn fs hlen p.2 (callsOk_mem fs hcalls p hp)

theorem funcField_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) (p : String × KFn) (i : Nat) (hpi : (p, i) ∈ fs.zipIdx) :
    Convert.funcField (ktreesMod fs) i (kfnFunc p.2) [p.2.2.term] =
      .ok (ktreeFnField i p.2 p.1) := by
  have hexp := exportAttrs_of fs (ktreesMod fs) rfl hlen p i hpi
  have hstart : Convert.startAttrs (ktreesMod fs) i = [] := rfl
  have hc := callsOk_mem fs hcalls p (List.fst_mem_of_mem_zipIdx hpi)
  obtain ⟨name, t, c⟩ := p
  have hfor := forest_body (reifies_ktree fs hlen t c hc) (ktreesMod fs).typeDefinitions 1
  have hty : Convert.funcTypeOf (ktreesMod fs) (kfnFunc ⟨t, c⟩).type =
      .ok ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩ := by
    cases t <;> with_unfolding_all rfl
  unfold Convert.funcField
  rw [hty, hfor]
  simp only [hexp, hstart, List.append_nil]
  cases t <;> with_unfolding_all rfl

theorem funcs_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) :
    (((ktreesMod fs).funcs.zip (fs.map fun p => [p.2.2.term])).zipIdx.mapM
      fun (x : (Func × List Fold.Term) × Nat) => Convert.funcField (ktreesMod fs) (0 + x.2) x.1.1 x.1.2) =
      .ok (fs.zipIdx.map fun (p, i) => ktreeFnField i p.2 p.1) := by
  have hz : (ktreesMod fs).funcs.zip (fs.map fun p => [p.2.2.term]) =
      fs.map fun p => (kfnFunc p.2, [p.2.2.term]) := by
    simp only [ktreesMod]
    exact List.zip_map'
  rw [hz, List.zipIdx_map, List.mapM_map]
  apply mapM_ok
  intro x hx
  obtain ⟨p, i⟩ := x
  simp only [Function.comp, Prod.map, id, Nat.zero_add]
  exact funcField_ktrees fs hlen hcalls p i hx

theorem decompile_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    Convert.decompile (ktreesMod fs) = .ok (ktreesAst fs) := by
  obtain ⟨v, hv⟩ := Input.ofModule_ok_iff.mpr
    (validate?_isSome_iff.mp (validate_ktrees fs hlen hnd hcalls))
  have hnfi : (ktreesMod fs).importedFunctions = [] := rfl
  have himp : (ktreesMod fs).imports = [] := rfl
  have hglob : (ktreesMod fs).globals = [] := rfl
  have hstart : (ktreesMod fs).start = none := rfl
  have hfl : (ktreesMod fs).funcs.length = fs.length := by simp [ktreesMod]
  have hlow := loweredExports_of fs (ktreesMod fs) himp hglob hfl rfl hlen
  have htypes : (ktreesMod fs).types.zipIdx.mapM (fun (r, i) => Convert.typeField i r) =
      .ok [binTypeField .i32, binTypeField .i64] := by
    with_unfolding_all rfl
  have hmem : (ktreesMod fs).memories = [] := rfl
  have hempty : ((ktreesMod fs).tables.isEmpty &&
      (ktreesMod fs).data.isEmpty && (ktreesMod fs).elems.isEmpty &&
      (ktreesMod fs).tags.isEmpty) = true := rfl
  unfold Convert.decompile
  simp only [hv, foldModule_ktrees fs hlen hcalls, hnfi, himp, hglob, hstart, List.length_nil,
    List.filter_nil, hlow, beq_self_eq_true, htypes, hempty,
    hmem, List.zipIdx_nil, List.map_nil, List.append_nil]
  simp only [bind, Except.bind, pure, Except.pure, List.foldlM_nil, List.mapM_nil]
  rw [funcs_ktrees fs hlen hcalls]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesP
