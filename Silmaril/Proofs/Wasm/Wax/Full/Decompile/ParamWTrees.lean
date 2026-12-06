module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.WTrees.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamETrees
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamWrites

@[expose] public section

/-! # Proofs: production decompile of modules whose bodies write locals before their value

The module plumbing (type section, function table, exports, module context, validation,
fields) is that of `ParamETrees`, restated for `WFnL`. Only the body facts differ:

* **Body context.** `bodyOf fs f` is production's: the module context with the parameters,
  then the declared locals, all `set` (`bodyOf_local`, `bodyOf_func`).
* **Writes** (`reifies_set`, `reifies_sets`). A well-typed write `(k, e)` is `reifiesS_set` on
  the tree's `ReifiesP` (`reifies_etreeIn`). Local `k` exists by the partition (`setOk`), so it
  is `⟨.set, num t⟩` in the body context, and `k < 2 ^ 32` by `wlocalsBoundedL`.
* **Body** (`wbody_facts`). `forest_seq` composes the writes with the value
  (`reifiesW_of_reifiesP`):
  - production validation succeeds and records the writes in order;
  - the fold gives one arity-0 entry per write, then the value;
  - the forest converts to `WFnL.stmts`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.WTreesP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumSigP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.WritesP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ETreesP (idx_eq localTy_eq localsCheck_nums
  mem_zipIdx optMapM funcType_unnamed funcType_named typeField_sig declOf declsOf_eq
  reifies_etreeIn)

/-- The functions without their writes, for the signature list of `reifies_etreeIn`. -/
def toEs (fs : List (String × WFnL)) : List (String × EFnL) := fs.map fun p => (p.1, p.2.toE)

theorem sigs_toEs (fs : List (String × WFnL)) : efnSigsL (toEs fs) = wfnSigsL fs := by
  simp [efnSigsL, wfnSigsL, toEs, WFnL.toE]

/-- The defined types, which are also the function table. -/
def dts (fs : List (String × WFnL)) : List DefType := (wfnSigsL fs).map sigDef

def ctxOf (fs : List (String × WFnL)) : Context :=
  moduleCtx (wtreesModL fs) (moduleCtx' (wtreesModL fs) (dts fs) [] (dts fs)) [] [] [] [] []

/-- The body context of function `f`: its parameters, then its declared locals (all set). -/
def bodyOf (fs : List (String × WFnL)) (f : WFnL) : Context :=
  (ctxOf fs).funcBody (nums f.sig.1).toList (nums [f.sig.2]).toList
    (f.locals.map fun nt => ⟨.set, Ty.num nt⟩)

/-- The fold tree of a write `(k, e)`. -/
def setTerm (w : Nat × ETree) : Fold.Term :=
  .node (Fold.head (.localSet ⟨Convert.idx w.1⟩)) 0 [w.2.term] []

/-- The body forest: one tree per write, then the value. -/
def wterms (f : WFnL) : List Fold.Term := f.sets.map setTerm ++ [f.body.term]

theorem bodyOf_local (fs : List (String × WFnL)) (f : WFnL) (k : Nat) :
    (bodyOf fs f).locals[k]? = ((f.sig.1 ++ f.locals)[k]?).map fun nt => ⟨.set, Ty.num nt⟩ := by
  simp only [bodyOf, Context.funcBody, toList_nums, List.map_map]
  rw [← List.getElem?_map, List.map_append]
  rfl

theorem ctx_funcs (fs : List (String × WFnL)) : (ctxOf fs).funcs = dts fs := by
  simp [ctxOf, moduleCtx, moduleCtx', CExternType.funcs]

theorem bodyOf_func (fs : List (String × WFnL)) (f : WFnL) (j : Nat) :
    (bodyOf fs f).funcs[j]? = ((efnSigsL (toEs fs))[j]?).map sigDef := by
  rw [show (bodyOf fs f).funcs = (ctxOf fs).funcs from rfl, ctx_funcs, dts, List.getElem?_map,
    sigs_toEs]

theorem sigs_length (fs : List (String × WFnL)) : (wfnSigsL fs).length = fs.length := by
  simp [wfnSigsL]

/-! ## Writes and bodies -/

/-- **A well-typed write is a statement** in the body context: the tree's prefix, then
`x_k = w`, writing `[k]`. -/
theorem reifies_set (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32) (f : WFnL)
    (hps : (f.sig.1 ++ f.locals).length < 2 ^ 32) (w : Nat × ETree)
    (hw : setOk f.sig.1 f.locals (wfnSigsL fs) w = true) :
    ReifiesS (bodyOf fs f) (setCode w) [w.1] (setTerm w) w.2.pw.1 (setWax w.1 w.2.pw.2) := by
  obtain ⟨k, e⟩ := w
  unfold setOk at hw
  split at hw
  · rename_i t ht
    have he : e.ty? (f.sig.1 ++ f.locals) (efnSigsL (toEs fs)) = some t := by
      rw [sigs_toEs]; simpa using hw
    rw [localTy_eq] at ht
    have hk : k < 2 ^ 32 := by have := (List.getElem?_eq_some_iff.mp ht).1; omega
    have hl : (bodyOf fs f).locals[(⟨⟨k, hk⟩⟩ : LocalIdx).toNat]? = some ⟨.set, Ty.num t⟩ := by
      show (bodyOf fs f).locals[k]? = _
      rw [bodyOf_local, ht]; rfl
    have hr := reifies_etreeIn (toEs fs) (by simpa [toEs] using hlen) _ hps (bodyOf fs f)
      (bodyOf_local fs f) (bodyOf_func fs f) e t he
    have := reifiesS_set ⟨⟨k, hk⟩⟩ hl (reifiesW_of_reifiesP hr)
    simp only [setCode, setTerm, idx_eq k hk]
    exact this
  · cases hw

/-- The writes of a function, as reified statements in order. -/
theorem reifies_sets (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32) (f : WFnL)
    (hps : (f.sig.1 ++ f.locals).length < 2 ^ 32) :
    ∀ ws : List (Nat × ETree), (∀ w ∈ ws, setOk f.sig.1 f.locals (wfnSigsL fs) w = true) →
      ∃ ss : List (ReifiedS (bodyOf fs f)), ss.flatMap (·.code) = ws.flatMap setCode ∧
        ss.flatMap (·.ws) = ws.map (·.1) ∧ ss.map (·.term) = ws.map setTerm ∧
        ss.flatMap (fun s => s.pre ++ [s.wax]) = ws.flatMap setStmts
  | [], _ => ⟨[], rfl, rfl, rfl, rfl⟩
  | w :: ws, h => by
    obtain ⟨ss, h1, h2, h3, h4⟩ := reifies_sets fs hlen f hps ws fun x hx =>
      h x (List.mem_cons_of_mem w hx)
    refine ⟨⟨_, _, _, _, _, reifies_set fs hlen f hps w (h w List.mem_cons_self)⟩ :: ss,
      ?_, ?_, ?_, ?_⟩
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · simp only [List.flatMap_cons, h4]; rfl

/-- **Each body**: production validation succeeds, the fold gives one arity-0 entry per write
then the value, and the forest converts to `WFnL.stmts`. -/
theorem wbody_facts (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32)
    (hb : wlocalsBoundedL fs) (htys : wtypesOkL fs = true) (p : String × WFnL) (hm : p ∈ fs) :
    (checkSeq atomC tyOkC (bodyOf fs p.2) [] false (some (nums [p.2.sig.2]).toList)
      p.2.code).isSome ∧
    Fold.foldSeq Stack.oracle ⟨bodyOf fs p.2, [], false⟩ [] p.2.code =
      (p.2.body.term, 1) :: (p.2.sets.map fun w => (setTerm w, 0)).reverse ∧
    (∀ (tys : List Silmaril.Wasm.SubType) (d : Nat),
      Convert.forest tys d (wterms p.2) = .ok (p.2.stmts, [])) := by
  have hps : (p.2.sig.1 ++ p.2.locals).length < 2 ^ 32 := by
    rw [List.length_append]; exact hb p hm
  have hall := List.all_eq_true.mp htys p hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  obtain ⟨hsets, hty⟩ := hall
  have he : p.2.body.ty? (p.2.sig.1 ++ p.2.locals) (efnSigsL (toEs fs)) = some p.2.sig.2 := by
    rw [sigs_toEs]; exact hty
  have hr := reifiesW_of_reifiesP (reifies_etreeIn (toEs fs) (by simpa [toEs] using hlen) _ hps
    (bodyOf fs p.2) (bodyOf_local fs p.2) (bodyOf_func fs p.2) p.2.body p.2.sig.2 he)
  obtain ⟨ss, h1, h2, h3, h4⟩ := reifies_sets fs hlen p.2 hps p.2.sets
    (fun w hw => List.all_eq_true.mp hsets w hw)
  obtain ⟨hc, hf, -, hcv⟩ := forest_seq ss hr
  refine ⟨?_, ?_, fun tys d => ?_⟩
  · have := hc [] (some (nums [p.2.sig.2]).toList) []
    rw [h1, List.append_nil] at this
    rw [WFnL.code, this, toList_nums]
    simp only [List.map_cons, List.map_nil, List.nil_append, checkSeq, endPad, Bool.false_eq_true,
      ↓reduceIte, List.replicate_zero, resOk_num, Bool.and_true]
    have hs : resSub (bodyOf fs p.2).toTypeCtx [Ty.num p.2.sig.2] [Ty.num p.2.sig.2] = true :=
      resSub_num _ [p.2.sig.2]
    simp [hs, withWrites]
  · rw [WFnL.code, ← h1, hf]
    congr 1
    have := congrArg (List.map fun t => (t, 0)) h3
    simp only [List.map_map] at this
    rw [show (fun s : ReifiedS (bodyOf fs p.2) => (s.term, 0)) =
      (fun t => (t, 0)) ∘ (·.term) from rfl, this]
    rfl
  · rw [wterms, ← h3, hcv, h4]
    simp [WFnL.stmts, ETree.stmts, List.append_assoc]

/-! ## The type section and function table -/

theorem sig_at (fs : List (String × WFnL)) {p : String × WFnL} {i : Nat} (h : (p, i) ∈ fs.zipIdx) :
    (wfnSigsL fs)[i]? = some p.2.sig := by
  rw [wfnSigsL, List.getElem?_map, (mem_zipIdx h).2]; rfl

theorem types_wtrees (fs : List (String × WFnL)) : (wtreesModL fs).types = (wfnSigsL fs).map sigRec := by
  simp [wtreesModL, wfnSigsL]

theorem types_eq (fs : List (String × WFnL)) :
    defaultCheckers.types? {} (wtreesModL fs).types = some (dts fs) := by
  rw [types_wtrees]; exact typesCheck_sigs (wfnSigsL fs) {}

theorem type_at (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32) {p : String × WFnL} {i : Nat}
    (h : (p, i) ∈ fs.zipIdx) :
    ({ types := dts fs } : Context).type? ⟨Convert.idx i⟩ = some (sigDef p.2.sig) := by
  have hi : i < 2 ^ 32 := by have := (mem_zipIdx h).1; omega
  rw [idx_eq i hi, dts, type_sigs _ i hi, sig_at fs h]; rfl


/-- Function `i` of the module. -/
def wfnFunc (x : (String × WFnL) × Nat) : Func :=
  Func.mk ⟨Convert.idx x.2⟩ (x.1.2.locals.map ValType.num) x.1.2.code

theorem funcs_wtrees (fs : List (String × WFnL)) : (wtreesModL fs).funcs = fs.zipIdx.map wfnFunc :=
  rfl

theorem zipIdx_sigs (fs : List (String × WFnL)) :
    fs.zipIdx.map (fun x => sigDef x.1.2.sig) = dts fs := by
  rw [show (fun x : (String × WFnL) × Nat => sigDef x.1.2.sig) = (fun p => sigDef p.2.sig) ∘ Prod.fst
    from rfl, ← List.map_map, List.zipIdx_map_fst, dts, wfnSigsL, List.map_map]; rfl

theorem fdts_eq (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32) :
    (wtreesModL fs).funcs.mapM (fun f => ({ types := dts fs } : Context).type? f.type) =
      some (dts fs) := by
  rw [funcs_wtrees, List.mapM_map]
  conv_rhs => rw [← zipIdx_sigs]
  apply optMapM
  intro x hx
  obtain ⟨p, i⟩ := x
  exact type_at fs hlen hx


/-! ## Validation -/



/-! ## Validation -/


theorem ctx_types (fs : List (String × WFnL)) : (ctxOf fs).types = dts fs := rfl

theorem funcCheck_wfn (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32)
    (hb : wlocalsBoundedL fs) (htys : wtypesOkL fs = true) {p : String × WFnL} {i : Nat}
    (h : (p, i) ∈ fs.zipIdx) :
    funcCheck tyOkC exprC (ctxOf fs) (wfnFunc (p, i)) (sigDef p.2.sig) = true := by
  have hm := List.fst_mem_of_mem_zipIdx h
  have hr := wbody_facts fs hlen hb htys p hm
  have ht : (ctxOf fs).type? (wfnFunc (p, i)).type = some (sigDef p.2.sig) := type_at fs hlen h
  unfold funcCheck
  simp only [ht, ↓reduceIte, expand_sig, show (wfnFunc (p, i)).locals = p.2.locals.map ValType.num
    from rfl, localsCheck_nums]
  obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.mp hr.1
  unfold exprC checkExpr?
  rw [show (wfnFunc (p, i)).body = p.2.code from rfl]
  have hr'' : checkSeq atomC tyOkC ((ctxOf fs).funcBody (nums p.2.sig.1).toList
      (nums [p.2.sig.2]).toList (p.2.locals.map fun nt => ⟨.set, Ty.num nt⟩)) [] false
      (some (nums [p.2.sig.2]).toList) p.2.code = some r := hr'
  rw [hr'']
  simp only [toList_nums, List.map_cons, List.map_nil, resOk_num, Bool.true_and]

theorem allPairs_wfn (C : Context) : ∀ (l : List ((String × WFnL) × Nat)),
    (∀ x ∈ l, funcCheck tyOkC exprC C (wfnFunc x) (sigDef x.1.2.sig) = true) →
      allPairs (funcCheck tyOkC exprC C) (l.map wfnFunc) (l.map fun x => sigDef x.1.2.sig) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, allPairs, h x List.mem_cons_self, Bool.true_and]
    exact allPairs_wfn C xs fun y hy => h y (List.mem_cons_of_mem x hy)

theorem globals_nil (fs : List (String × WFnL)) :
    defaultCheckers.globals? (moduleCtx' (wtreesModL fs) (dts fs) [] (dts fs)) [] = some [] := by
  with_unfolding_all rfl

theorem funcs_len (fs : List (String × WFnL)) : (ctxOf fs).funcs.length = fs.length := by
  rw [ctx_funcs, dts, List.length_map, sigs_length]

theorem validate_wtrees (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : wlocalsBoundedL fs) (htys : wtypesOkL fs = true) :
    (validate? (wtreesModL fs)).isSome := by
  have hex : (wtreesModL fs).exports = expOf fs := rfl
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (exports_isSome_of fs (ctxOf fs) (funcs_len fs) hlen)
  have hfunc : defaultCheckers.func = funcCheck tyOkC exprC := rfl
  unfold validate? checkModule?
  have himp : (wtreesModL fs).imports = [] := rfl
  have htags : (wtreesModL fs).tags = [] := rfl
  have hglob : (wtreesModL fs).globals = [] := rfl
  have htab : (wtreesModL fs).tables = [] := rfl
  have hmem : (wtreesModL fs).memories = [] := rfl
  have hdata : (wtreesModL fs).data = [] := rfl
  have helems : (wtreesModL fs).elems = [] := rfl
  have hstart : (wtreesModL fs).start = none := rfl
  have hctx : moduleCtx (wtreesModL fs) (moduleCtx' (wtreesModL fs) (dts fs) [] (dts fs))
      [] [] [] [] [] = ctxOf fs := rfl
  have hall : allPairs (funcCheck tyOkC exprC (ctxOf fs)) (wtreesModL fs).funcs (dts fs) = true := by
    rw [funcs_wtrees, ← zipIdx_sigs]
    exact allPairs_wfn (ctxOf fs) fs.zipIdx fun x hx => by
      obtain ⟨p, i⟩ := x; exact funcCheck_wfn fs hlen hb htys hx
  simp only [types_eq, Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil,
    Option.pure_def, fdts_eq fs hlen, htags, htab, hmem, hdata, helems, hstart,
    List.map_nil, hfunc, List.all_nil, Option.all_none, allPairs, Bool.and_true, Bool.true_and]
  rw [hglob, globals_nil]
  simp only [Option.bind_some, hctx, hall, ite_true, hex, hxs, names_expOf, hnd]
  rfl

/-! ## Fold -/

theorem funcState_wfn (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32) {p : String × WFnL}
    {i : Nat} (h : (p, i) ∈ fs.zipIdx) :
    Stack.funcState? (ctxOf fs) (wfnFunc (p, i)) = some ⟨bodyOf fs p.2, [], false⟩ := by
  have ht : (ctxOf fs).type? (wfnFunc (p, i)).type = some (sigDef p.2.sig) := type_at fs hlen h
  simp only [Stack.funcState?, ht, Option.bind_eq_bind, Option.bind_some, expand_sig,
    show (wfnFunc (p, i)).locals = p.2.locals.map ValType.num from rfl, localsCheck_nums]
  rfl

theorem foldFunc_wfn (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32)
    (hb : wlocalsBoundedL fs) (htys : wtypesOkL fs = true) {p : String × WFnL} {i : Nat}
    (h : (p, i) ∈ fs.zipIdx) :
    Stack.foldFunc? (ctxOf fs) (wfnFunc (p, i)) = some (wterms p.2) := by
  have hm := List.fst_mem_of_mem_zipIdx h
  have hf := (wbody_facts fs hlen hb htys p hm).2.1
  simp only [Stack.foldFunc?, funcState_wfn fs hlen h, Option.map_some, Fold.fold]
  rw [show (wfnFunc (p, i)).body = p.2.code from rfl, hf]
  simp [Fold.forest, wterms, Function.comp_def]

theorem moduleContext_wtrees (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32) :
    Stack.moduleContext? (wtreesModL fs) = some (ctxOf fs) := by
  have himp : (wtreesModL fs).imports = [] := rfl
  have htags : (wtreesModL fs).tags = [] := rfl
  have hglob : (wtreesModL fs).globals = [] := rfl
  have htab : (wtreesModL fs).tables = [] := rfl
  have helems : (wtreesModL fs).elems = [] := rfl
  unfold Stack.moduleContext?
  simp only [types_eq, Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil,
    Option.pure_def, fdts_eq fs hlen, htags, htab, helems, List.map_nil]
  rw [hglob, globals_nil]
  rfl

theorem foldModule_wtrees (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32)
    (hb : wlocalsBoundedL fs) (htys : wtypesOkL fs = true) :
    Stack.foldModule? (wtreesModL fs) = some (fs.map fun p => wterms p.2) := by
  unfold Stack.foldModule?
  rw [moduleContext_wtrees fs hlen]
  simp only [Option.bind_eq_bind, Option.bind_some, funcs_wtrees]
  rw [show (fs.map fun p => wterms p.2) = fs.zipIdx.map (fun x => wterms x.1.2) by
    rw [show (fun x : (String × WFnL) × Nat => wterms x.1.2) = (fun p => wterms p.2) ∘ Prod.fst
      from rfl, ← List.map_map, List.zipIdx_map_fst], List.mapM_map]
  apply optMapM
  intro x hx
  obtain ⟨p, i⟩ := x
  exact foldFunc_wfn fs hlen hb htys hx

/-! ## Signatures and fields -/





theorem typeDefinitions_wtrees (fs : List (String × WFnL)) :
    (wtreesModL fs).typeDefinitions = (wfnSigsL fs).map sigSub := by
  simp only [Module.typeDefinitions, wtreesModL, wfnSigsL]
  induction fs with
  | nil => rfl
  | cons p ps ih => simp [List.flatMap_cons, sigRec] at ih ⊢; exact ih

theorem funcTypeOf_at (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32) {p : String × WFnL}
    {i : Nat} (h : (p, i) ∈ fs.zipIdx) :
    Convert.funcTypeOf (wtreesModL fs) ⟨Convert.idx i⟩ =
      .ok ⟨p.2.sig.1.map ValType.num, [ValType.num p.2.sig.2]⟩ := by
  have hi : i < 2 ^ 32 := by have := (mem_zipIdx h).1; omega
  unfold Convert.funcTypeOf
  rw [typeDefinitions_wtrees, show (⟨Convert.idx i⟩ : Idx .type_).toNat = i from
    Nat.mod_eq_of_lt hi, List.getElem?_map, sig_at fs h]
  rfl




theorem funcField_wtrees (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32)
    (hb : wlocalsBoundedL fs) (htys : wtypesOkL fs = true) {p : String × WFnL} {i : Nat}
    (h : (p, i) ∈ fs.zipIdx) :
    Convert.funcField (wtreesModL fs) i (wfnFunc (p, i)) (wterms p.2) =
      .ok (wtreeFnFieldL i p.2 p.1) := by
  have hm := List.fst_mem_of_mem_zipIdx h
  have hi : i < 2 ^ 32 := by have := (mem_zipIdx h).1; omega
  have hfor := (wbody_facts fs hlen hb htys p hm).2.2 (wtreesModL fs).typeDefinitions 1
  have hexp := exportAttrs_of fs (wtreesModL fs) rfl hlen p i h
  have hstart : Convert.startAttrs (wtreesModL fs) i = [] := rfl
  have hft := funcTypeOf_at fs hlen h
  have hnt := funcType_named p.2.sig
  unfold Convert.funcField
  simp only [show (wfnFunc (p, i)).type = ⟨Convert.idx i⟩ from rfl, hft, bind, Except.bind,
    List.length_map, hnt, pure, Except.pure, hfor, hexp, hstart, List.append_nil,
    List.contains_nil]
  rw [mapM_ok (G := declOf p.2.sig.1.length)]
  · rw [show (wfnFunc (p, i)).locals = p.2.locals.map ValType.num from rfl, declsOf_eq]
    rw [show (⟨Convert.idx i⟩ : Idx .type_).toNat = i from Nat.mod_eq_of_lt hi]
    rfl
  · intro x hx
    rw [show (wfnFunc (p, i)).locals = p.2.locals.map ValType.num from rfl, List.zipIdx_map,
      List.mem_map] at hx
    obtain ⟨⟨t, j⟩, _, rfl⟩ := hx
    rfl

theorem funcs_fields (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32)
    (hb : wlocalsBoundedL fs) (htys : wtypesOkL fs = true) :
    (((wtreesModL fs).funcs.zip (fs.map fun p => wterms p.2)).zipIdx.mapM
      fun (x : (Func × List Fold.Term) × Nat) => Convert.funcField (wtreesModL fs) (0 + x.2) x.1.1 x.1.2) =
      .ok (fs.zipIdx.map fun (p, i) => wtreeFnFieldL i p.2 p.1) := by
  have hz : ((wtreesModL fs).funcs.zip (fs.map fun p => wterms p.2)).zipIdx =
      fs.zipIdx.map fun x => ((wfnFunc x, wterms x.1.2), x.2) := by
    rw [funcs_wtrees]
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      simp [wfnFunc]
  rw [hz, List.mapM_map]
  apply mapM_ok
  intro x hx
  obtain ⟨p, i⟩ := x
  simp only [Function.comp, Nat.zero_add]
  exact funcField_wtrees fs hlen hb htys hx

theorem types_fields (fs : List (String × WFnL)) :
    (wtreesModL fs).types.zipIdx.mapM (fun (r, i) => Convert.typeField i r) =
      .ok (fs.zipIdx.map fun (p, i) => sigTypeField i p.2.sig) := by
  have hz : (wtreesModL fs).types.zipIdx = fs.zipIdx.map fun x => (sigRec x.1.2.sig, x.2) := by
    apply List.ext_getElem
    · simp [wtreesModL]
    · intro n h1 h2
      simp [wtreesModL]
  rw [hz, List.mapM_map]
  apply mapM_ok
  intro x _
  obtain ⟨p, i⟩ := x
  exact typeField_sig i p.2.sig

theorem decompile_wtrees (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : wlocalsBoundedL fs) (htys : wtypesOkL fs = true) :
    Convert.decompile (wtreesModL fs) = .ok (wtreesAstL fs) := by
  obtain ⟨v, hv⟩ := Input.ofModule_ok_iff.mpr
    (validate?_isSome_iff.mp (validate_wtrees fs hlen hnd hb htys))
  have hnfi : (wtreesModL fs).importedFunctions = [] := rfl
  have himp : (wtreesModL fs).imports = [] := rfl
  have hglob : (wtreesModL fs).globals = [] := rfl
  have hstart : (wtreesModL fs).start = none := rfl
  have hfl : (wtreesModL fs).funcs.length = fs.length := by simp [wtreesModL]
  have hlow := loweredExports_of fs (wtreesModL fs) himp hglob hfl rfl hlen
  have hempty : ((wtreesModL fs).memories.isEmpty && (wtreesModL fs).tables.isEmpty &&
      (wtreesModL fs).data.isEmpty && (wtreesModL fs).elems.isEmpty &&
      (wtreesModL fs).tags.isEmpty) = true := rfl
  unfold Convert.decompile
  simp only [hv, foldModule_wtrees fs hlen hb htys, hnfi, himp, hglob, hstart, List.length_nil,
    List.filter_nil, hlow, beq_self_eq_true, types_fields, hempty]
  simp only [bind, Except.bind, pure, Except.pure, List.foldlM_nil, List.zipIdx_nil, List.mapM_nil]
  rw [funcs_fields fs hlen hb htys]
  simp only [↓reduceIte, List.append_nil, wtreesAstL]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.WTreesP
