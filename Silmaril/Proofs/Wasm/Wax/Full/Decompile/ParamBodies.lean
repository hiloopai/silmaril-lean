module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Bodies.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamETrees

@[expose] public section

/-! # Proofs: the generic module theorem for numeric-signature modules with declared locals

`decompile_bfns` and `validate_bfns` prove production `Convert.decompile` and validation of
`bfnMod fs` from `BodyOk` for each body alone. `BodyOk` asks three things of a body in
production's body context `bodyOf fs f`:
* production validation succeeds against the result type;
* the fold gives `f.terms`;
* the forest converts to `f.stmts`.

The type section, function table, exports, module context and fields are handled once here.
A profile supplies `BodyOk` from its trees. Its body context is described by `bodyOf_local`
(parameters, then declared locals, all `set`) and `bodyOf_func` (the function table). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BodiesP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumSigP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ETreesP (idx_eq localsCheck_nums
  mem_zipIdx optMapM funcType_unnamed funcType_named typeField_sig declOf declsOf_eq)

/-- The defined types, which are also the function table. -/
def dts (fs : List (String × BFn)) : List DefType := (bfnSigs fs).map sigDef

def ctxOf (fs : List (String × BFn)) : Context :=
  moduleCtx (bfnMod fs) (moduleCtx' (bfnMod fs) (dts fs) [] (dts fs)) [] [] [] [] []

/-- The body context of function `f`: its parameters, then its declared locals (all set). -/
def bodyOf (fs : List (String × BFn)) (f : BFn) : Context :=
  (ctxOf fs).funcBody (nums f.sig.1).toList (nums [f.sig.2]).toList
    (f.locals.map fun nt => ⟨.set, Ty.num nt⟩)

/-- What the module proof needs of one body, in production's body context. -/
def BodyOk (fs : List (String × BFn)) (f : BFn) : Prop :=
  (checkSeq atomC tyOkC (bodyOf fs f) [] false (some (nums [f.sig.2]).toList) f.code).isSome ∧
  Fold.fold Stack.oracle (⟨bodyOf fs f, [], false⟩ : Stack.State) f.code = f.terms ∧
  ∀ (tys : List Silmaril.Wasm.SubType) (d : Nat), Convert.forest tys d f.terms = .ok (f.stmts, [])

theorem bodyOf_local (fs : List (String × BFn)) (f : BFn) (k : Nat) :
    (bodyOf fs f).locals[k]? = ((f.sig.1 ++ f.locals)[k]?).map fun nt => ⟨.set, Ty.num nt⟩ := by
  simp only [bodyOf, Context.funcBody, toList_nums, List.map_map]
  rw [← List.getElem?_map, List.map_append]
  rfl

theorem ctx_funcs (fs : List (String × BFn)) : (ctxOf fs).funcs = dts fs := by
  simp [ctxOf, moduleCtx, moduleCtx', CExternType.funcs]

theorem bodyOf_func (fs : List (String × BFn)) (f : BFn) (j : Nat) :
    (bodyOf fs f).funcs[j]? = ((bfnSigs fs)[j]?).map sigDef := by
  rw [show (bodyOf fs f).funcs = (ctxOf fs).funcs from rfl, ctx_funcs, dts, List.getElem?_map]

theorem sigs_length (fs : List (String × BFn)) : (bfnSigs fs).length = fs.length := by
  simp [bfnSigs]

/-! ## The type section and function table -/

theorem sig_at (fs : List (String × BFn)) {p : String × BFn} {i : Nat} (h : (p, i) ∈ fs.zipIdx) :
    (bfnSigs fs)[i]? = some p.2.sig := by
  rw [bfnSigs, List.getElem?_map, (mem_zipIdx h).2]; rfl

theorem types_bfns (fs : List (String × BFn)) : (bfnMod fs).types = (bfnSigs fs).map sigRec := by
  simp [bfnMod, bfnSigs]

theorem types_eq (fs : List (String × BFn)) :
    defaultCheckers.types? {} (bfnMod fs).types = some (dts fs) := by
  rw [types_bfns]; exact typesCheck_sigs (bfnSigs fs) {}

theorem type_at (fs : List (String × BFn)) (hlen : fs.length < 2 ^ 32) {p : String × BFn} {i : Nat}
    (h : (p, i) ∈ fs.zipIdx) :
    ({ types := dts fs } : Context).type? ⟨Convert.idx i⟩ = some (sigDef p.2.sig) := by
  have hi : i < 2 ^ 32 := by have := (mem_zipIdx h).1; omega
  rw [idx_eq i hi, dts, type_sigs _ i hi, sig_at fs h]; rfl


/-- Function `i` of the module. -/
def bfnFunc (x : (String × BFn) × Nat) : Func :=
  Func.mk ⟨Convert.idx x.2⟩ (x.1.2.locals.map ValType.num) x.1.2.code

theorem funcs_bfns (fs : List (String × BFn)) : (bfnMod fs).funcs = fs.zipIdx.map bfnFunc :=
  rfl

theorem zipIdx_sigs (fs : List (String × BFn)) :
    fs.zipIdx.map (fun x => sigDef x.1.2.sig) = dts fs := by
  rw [show (fun x : (String × BFn) × Nat => sigDef x.1.2.sig) = (fun p => sigDef p.2.sig) ∘ Prod.fst
    from rfl, ← List.map_map, List.zipIdx_map_fst, dts, bfnSigs, List.map_map]; rfl

theorem fdts_eq (fs : List (String × BFn)) (hlen : fs.length < 2 ^ 32) :
    (bfnMod fs).funcs.mapM (fun f => ({ types := dts fs } : Context).type? f.type) =
      some (dts fs) := by
  rw [funcs_bfns, List.mapM_map]
  conv_rhs => rw [← zipIdx_sigs]
  apply optMapM
  intro x hx
  obtain ⟨p, i⟩ := x
  exact type_at fs hlen hx


/-! ## Validation -/



/-! ## Validation -/


theorem ctx_types (fs : List (String × BFn)) : (ctxOf fs).types = dts fs := rfl

theorem funcCheck_bfn (fs : List (String × BFn)) (hlen : fs.length < 2 ^ 32)
    (hbody : ∀ p ∈ fs, BodyOk fs p.2) {p : String × BFn} {i : Nat}
    (h : (p, i) ∈ fs.zipIdx) :
    funcCheck tyOkC exprC (ctxOf fs) (bfnFunc (p, i)) (sigDef p.2.sig) = true := by
  have hm := List.fst_mem_of_mem_zipIdx h
  have hr := hbody p hm
  have ht : (ctxOf fs).type? (bfnFunc (p, i)).type = some (sigDef p.2.sig) := type_at fs hlen h
  unfold funcCheck
  simp only [ht, ↓reduceIte, expand_sig, show (bfnFunc (p, i)).locals = p.2.locals.map ValType.num
    from rfl, localsCheck_nums]
  obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.mp hr.1
  unfold exprC checkExpr?
  rw [show (bfnFunc (p, i)).body = p.2.code from rfl]
  have hr'' : checkSeq atomC tyOkC ((ctxOf fs).funcBody (nums p.2.sig.1).toList
      (nums [p.2.sig.2]).toList (p.2.locals.map fun nt => ⟨.set, Ty.num nt⟩)) [] false
      (some (nums [p.2.sig.2]).toList) p.2.code = some r := hr'
  rw [hr'']
  simp only [toList_nums, List.map_cons, List.map_nil, resOk_num, Bool.true_and]

theorem allPairs_bfn (C : Context) : ∀ (l : List ((String × BFn) × Nat)),
    (∀ x ∈ l, funcCheck tyOkC exprC C (bfnFunc x) (sigDef x.1.2.sig) = true) →
      allPairs (funcCheck tyOkC exprC C) (l.map bfnFunc) (l.map fun x => sigDef x.1.2.sig) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, allPairs, h x List.mem_cons_self, Bool.true_and]
    exact allPairs_bfn C xs fun y hy => h y (List.mem_cons_of_mem x hy)

theorem globals_nil (fs : List (String × BFn)) :
    defaultCheckers.globals? (moduleCtx' (bfnMod fs) (dts fs) [] (dts fs)) [] = some [] := by
  with_unfolding_all rfl

theorem funcs_len (fs : List (String × BFn)) : (ctxOf fs).funcs.length = fs.length := by
  rw [ctx_funcs, dts, List.length_map, sigs_length]

theorem validate_bfns (fs : List (String × BFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hbody : ∀ p ∈ fs, BodyOk fs p.2) :
    (validate? (bfnMod fs)).isSome := by
  have hex : (bfnMod fs).exports = expOf fs := rfl
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (exports_isSome_of fs (ctxOf fs) (funcs_len fs) hlen)
  have hfunc : defaultCheckers.func = funcCheck tyOkC exprC := rfl
  unfold validate? checkModule?
  have himp : (bfnMod fs).imports = [] := rfl
  have htags : (bfnMod fs).tags = [] := rfl
  have hglob : (bfnMod fs).globals = [] := rfl
  have htab : (bfnMod fs).tables = [] := rfl
  have hmem : (bfnMod fs).memories = [] := rfl
  have hdata : (bfnMod fs).data = [] := rfl
  have helems : (bfnMod fs).elems = [] := rfl
  have hstart : (bfnMod fs).start = none := rfl
  have hctx : moduleCtx (bfnMod fs) (moduleCtx' (bfnMod fs) (dts fs) [] (dts fs))
      [] [] [] [] [] = ctxOf fs := rfl
  have hall : allPairs (funcCheck tyOkC exprC (ctxOf fs)) (bfnMod fs).funcs (dts fs) = true := by
    rw [funcs_bfns, ← zipIdx_sigs]
    exact allPairs_bfn (ctxOf fs) fs.zipIdx fun x hx => by
      obtain ⟨p, i⟩ := x; exact funcCheck_bfn fs hlen hbody hx
  simp only [types_eq, Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil,
    Option.pure_def, fdts_eq fs hlen, htags, htab, hmem, hdata, helems, hstart,
    List.map_nil, hfunc, List.all_nil, Option.all_none, allPairs, Bool.and_true, Bool.true_and]
  rw [hglob, globals_nil]
  simp only [Option.bind_some, hctx, hall, ite_true, hex, hxs, names_expOf, hnd]
  rfl

/-! ## Fold -/

theorem funcState_bfn (fs : List (String × BFn)) (hlen : fs.length < 2 ^ 32) {p : String × BFn}
    {i : Nat} (h : (p, i) ∈ fs.zipIdx) :
    Stack.funcState? (ctxOf fs) (bfnFunc (p, i)) = some ⟨bodyOf fs p.2, [], false⟩ := by
  have ht : (ctxOf fs).type? (bfnFunc (p, i)).type = some (sigDef p.2.sig) := type_at fs hlen h
  simp only [Stack.funcState?, ht, Option.bind_eq_bind, Option.bind_some, expand_sig,
    show (bfnFunc (p, i)).locals = p.2.locals.map ValType.num from rfl, localsCheck_nums]
  rfl

theorem foldFunc_bfn (fs : List (String × BFn)) (hlen : fs.length < 2 ^ 32)
    (hbody : ∀ p ∈ fs, BodyOk fs p.2) {p : String × BFn} {i : Nat}
    (h : (p, i) ∈ fs.zipIdx) :
    Stack.foldFunc? (ctxOf fs) (bfnFunc (p, i)) = some p.2.terms := by
  have hm := List.fst_mem_of_mem_zipIdx h
  have hf := (hbody p hm).2.1
  simp only [Stack.foldFunc?, funcState_bfn fs hlen h, Option.map_some]
  rw [show (bfnFunc (p, i)).body = p.2.code from rfl, hf]

theorem moduleContext_bfns (fs : List (String × BFn)) (hlen : fs.length < 2 ^ 32) :
    Stack.moduleContext? (bfnMod fs) = some (ctxOf fs) := by
  have himp : (bfnMod fs).imports = [] := rfl
  have htags : (bfnMod fs).tags = [] := rfl
  have hglob : (bfnMod fs).globals = [] := rfl
  have htab : (bfnMod fs).tables = [] := rfl
  have helems : (bfnMod fs).elems = [] := rfl
  unfold Stack.moduleContext?
  simp only [types_eq, Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil,
    Option.pure_def, fdts_eq fs hlen, htags, htab, helems, List.map_nil]
  rw [hglob, globals_nil]
  rfl

theorem foldModule_bfns (fs : List (String × BFn)) (hlen : fs.length < 2 ^ 32)
    (hbody : ∀ p ∈ fs, BodyOk fs p.2) :
    Stack.foldModule? (bfnMod fs) = some (fs.map fun p => p.2.terms) := by
  unfold Stack.foldModule?
  rw [moduleContext_bfns fs hlen]
  simp only [Option.bind_eq_bind, Option.bind_some, funcs_bfns]
  rw [show (fs.map fun p => p.2.terms) = fs.zipIdx.map (fun x => x.1.2.terms) by
    rw [show (fun x : (String × BFn) × Nat => x.1.2.terms) = (fun p => p.2.terms) ∘ Prod.fst
      from rfl, ← List.map_map, List.zipIdx_map_fst], List.mapM_map]
  apply optMapM
  intro x hx
  obtain ⟨p, i⟩ := x
  exact foldFunc_bfn fs hlen hbody hx

/-! ## Signatures and fields -/





theorem typeDefinitions_bfns (fs : List (String × BFn)) :
    (bfnMod fs).typeDefinitions = (bfnSigs fs).map sigSub := by
  simp only [Module.typeDefinitions, bfnMod, bfnSigs]
  induction fs with
  | nil => rfl
  | cons p ps ih => simp [List.flatMap_cons, sigRec] at ih ⊢; exact ih

theorem funcTypeOf_at (fs : List (String × BFn)) (hlen : fs.length < 2 ^ 32) {p : String × BFn}
    {i : Nat} (h : (p, i) ∈ fs.zipIdx) :
    Convert.funcTypeOf (bfnMod fs) ⟨Convert.idx i⟩ =
      .ok ⟨p.2.sig.1.map ValType.num, [ValType.num p.2.sig.2]⟩ := by
  have hi : i < 2 ^ 32 := by have := (mem_zipIdx h).1; omega
  unfold Convert.funcTypeOf
  rw [typeDefinitions_bfns, show (⟨Convert.idx i⟩ : Idx .type_).toNat = i from
    Nat.mod_eq_of_lt hi, List.getElem?_map, sig_at fs h]
  rfl




theorem funcField_bfns (fs : List (String × BFn)) (hlen : fs.length < 2 ^ 32)
    (hbody : ∀ p ∈ fs, BodyOk fs p.2) {p : String × BFn} {i : Nat}
    (h : (p, i) ∈ fs.zipIdx) :
    Convert.funcField (bfnMod fs) i (bfnFunc (p, i)) p.2.terms =
      .ok (bfnField i p.2 p.1) := by
  have hm := List.fst_mem_of_mem_zipIdx h
  have hi : i < 2 ^ 32 := by have := (mem_zipIdx h).1; omega
  have hfor := (hbody p hm).2.2 (bfnMod fs).typeDefinitions 1
  have hexp := exportAttrs_of fs (bfnMod fs) rfl hlen p i h
  have hstart : Convert.startAttrs (bfnMod fs) i = [] := rfl
  have hft := funcTypeOf_at fs hlen h
  have hnt := funcType_named p.2.sig
  unfold Convert.funcField
  simp only [show (bfnFunc (p, i)).type = ⟨Convert.idx i⟩ from rfl, hft, bind, Except.bind,
    List.length_map, hnt, pure, Except.pure, hfor, hexp, hstart, List.append_nil,
    List.contains_nil]
  rw [mapM_ok (G := declOf p.2.sig.1.length)]
  · rw [show (bfnFunc (p, i)).locals = p.2.locals.map ValType.num from rfl, declsOf_eq]
    rw [show (⟨Convert.idx i⟩ : Idx .type_).toNat = i from Nat.mod_eq_of_lt hi]
    rfl
  · intro x hx
    rw [show (bfnFunc (p, i)).locals = p.2.locals.map ValType.num from rfl, List.zipIdx_map,
      List.mem_map] at hx
    obtain ⟨⟨t, j⟩, _, rfl⟩ := hx
    rfl

theorem funcs_fields (fs : List (String × BFn)) (hlen : fs.length < 2 ^ 32)
    (hbody : ∀ p ∈ fs, BodyOk fs p.2) :
    (((bfnMod fs).funcs.zip (fs.map fun p => p.2.terms)).zipIdx.mapM
      fun (x : (Func × List Fold.Term) × Nat) => Convert.funcField (bfnMod fs) (0 + x.2) x.1.1 x.1.2) =
      .ok (fs.zipIdx.map fun (p, i) => bfnField i p.2 p.1) := by
  have hz : ((bfnMod fs).funcs.zip (fs.map fun p => p.2.terms)).zipIdx =
      fs.zipIdx.map fun x => ((bfnFunc x, x.1.2.terms), x.2) := by
    rw [funcs_bfns]
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      simp [bfnFunc]
  rw [hz, List.mapM_map]
  apply mapM_ok
  intro x hx
  obtain ⟨p, i⟩ := x
  simp only [Function.comp, Nat.zero_add]
  exact funcField_bfns fs hlen hbody hx

theorem types_fields (fs : List (String × BFn)) :
    (bfnMod fs).types.zipIdx.mapM (fun (r, i) => Convert.typeField i r) =
      .ok (fs.zipIdx.map fun (p, i) => sigTypeField i p.2.sig) := by
  have hz : (bfnMod fs).types.zipIdx = fs.zipIdx.map fun x => (sigRec x.1.2.sig, x.2) := by
    apply List.ext_getElem
    · simp [bfnMod]
    · intro n h1 h2
      simp [bfnMod]
  rw [hz, List.mapM_map]
  apply mapM_ok
  intro x _
  obtain ⟨p, i⟩ := x
  exact typeField_sig i p.2.sig

theorem decompile_bfns (fs : List (String × BFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hbody : ∀ p ∈ fs, BodyOk fs p.2) :
    Convert.decompile (bfnMod fs) = .ok (bfnAst fs) := by
  obtain ⟨v, hv⟩ := Input.ofModule_ok_iff.mpr
    (validate?_isSome_iff.mp (validate_bfns fs hlen hnd hbody))
  have hnfi : (bfnMod fs).importedFunctions = [] := rfl
  have himp : (bfnMod fs).imports = [] := rfl
  have hglob : (bfnMod fs).globals = [] := rfl
  have hstart : (bfnMod fs).start = none := rfl
  have hfl : (bfnMod fs).funcs.length = fs.length := by simp [bfnMod]
  have hlow := loweredExports_of fs (bfnMod fs) himp hglob hfl rfl hlen
  have hmem : (bfnMod fs).memories = [] := rfl
  have hempty : ((bfnMod fs).tables.isEmpty &&
      (bfnMod fs).data.isEmpty && (bfnMod fs).elems.isEmpty &&
      (bfnMod fs).tags.isEmpty) = true := rfl
  unfold Convert.decompile
  simp only [hv, foldModule_bfns fs hlen hbody, hnfi, himp, hglob, hstart, List.length_nil,
    List.filter_nil, hlow, beq_self_eq_true, types_fields, hempty,
    hmem, List.zipIdx_nil, List.map_nil, List.append_nil]
  simp only [bind, Except.bind, pure, Except.pure, List.foldlM_nil, List.mapM_nil]
  rw [funcs_fields fs hlen hbody]
  simp only [↓reduceIte, List.append_nil, bfnAst]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BodiesP
