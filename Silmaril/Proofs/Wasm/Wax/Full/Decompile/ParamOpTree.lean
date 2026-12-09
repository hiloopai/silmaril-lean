module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
public import Silmaril.Wasm.Wax.Full.Decompile.Stack.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms

@[expose] public section

/-! # Proofs: production decompile of every operator tree over two parameters

There are three inductions over the tree, one for each production stage that reads the body:

* `checkSeq_code`: the validator's sequence checker pushes one `t` per tree, on any stack;
* `foldSeq_code`: the typed fold oracle pushes the tree's `Fold.Term`, on any work stack;
* `term_wax`: `Convert.term` turns that term into `OpTree.wax`, with no statements and no label
  uses.

The module-level parts do not depend on the body, so they are closed by kernel evaluation for
each integer type: types, module context, function state, export order and the type field.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem parametric_binOp (C : Context) (S : List CValType) (t : IntType) (o : IntBinOp) :
    parametricCheck? (@tyOkC C.toTypeCtx) C S (.intBinOp t o) = none := by
  rfl

theorem popOk_two (Δ : TypeCtx) (S : List CValType) (t : IntType) :
    popOk Δ (S ++ [Ty.num (.int t), Ty.num (.int t)]) [Ty.num (.int t), Ty.num (.int t)] = true := by
  unfold popOk
  simp only [List.length_cons, List.length_nil, List.length_append]
  cases t <;> simp <;> with_unfolding_all rfl

theorem checkInstr_binOp (C : Context) (S : List CValType) (t : IntType) (o : IntBinOp) :
    checkInstr atomC tyOkC C (S ++ [Ty.num (.int t), Ty.num (.int t)]) (.intBinOp t o) =
      some (.normal 2 [] [Ty.num (.int t)]) := by
  simp only [checkInstr, directStep, atomC, atomicA?, parametric_binOp, numericCheck?,
    numericType?, Option.bind_some, finishCheck, popOk_two]
  rfl

theorem popOk_nil (Δ : TypeCtx) (S : List CValType) : popOk Δ S [] = true := by
  unfold popOk; simp; with_unfolding_all rfl

theorem checkInstr_localGet (C : Context) (S : List CValType) (x : LocalIdx) (t : CValType)
    (h : C.locals[x.toNat]? = some ⟨.set, t⟩) :
    checkInstr atomC tyOkC C S (.localGet x) = some (.normal 0 [] [t]) := by
  have hp : parametricCheck? (@tyOkC C.toTypeCtx) C S (.localGet x) = none := rfl
  have hn : numericCheck? C S (.localGet x) = none := rfl
  simp only [checkInstr, directStep, atomC, atomicA?, hp, hn, variableCheck?, variableType?, h,
    Option.bind_some, finishCheck, popOk_nil]
  rfl


theorem padStack_zero (S : List CValType) : padStack 0 S = S := rfl

theorem checkSeq_code (C : Context) (t : IntType)
    (hloc : ∀ k : Fin 2, C.locals[k.val]? = some ⟨.set, Ty.num (.int t)⟩)
    (hres : resOk tyOkC C.toTypeCtx [Ty.num (.int t)] = true) (hlo : localsOk C [] = true) :
    ∀ (e : OpTree) (S : List CValType) (g : Option (List CValType)) (rest : List Instr),
      checkSeq atomC tyOkC C S false g (e.code t ++ rest) =
        checkSeq atomC tyOkC C (S ++ [Ty.num (.int t)]) false g rest
  | .param k, S, g, rest => by
    simp only [OpTree.code, List.singleton_append, checkSeq, padFor, Bool.false_eq_true,
      ↓reduceIte, padStack_zero]
    rw [checkInstr_localGet C S ⟨⟨k.val, by omega⟩⟩ _ (hloc k)]
    simp only [hlo, hres, Bool.and_self, ↓reduceIte, Nat.sub_zero, List.take_length]
    have hC : C.initLocals [] = C := rfl
    rw [hC]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num (.int t)]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  | .bin o a b, S, g, rest => by
    simp only [OpTree.code, List.append_assoc]
    rw [checkSeq_code C t hloc hres hlo a, checkSeq_code C t hloc hres hlo b]
    simp only [checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
      padStack_zero, List.append_assoc, List.cons_append, List.nil_append]
    rw [checkInstr_binOp C S t o]
    simp only [hlo, hres, Bool.and_self, ↓reduceIte]
    have hC : C.initLocals [] = C := rfl
    have hs : List.take ((S ++ [Ty.num (.int t), Ty.num (.int t)]).length - 2)
        (S ++ [Ty.num (.int t), Ty.num (.int t)]) = S := by simp
    rw [hC, hs]
    have h2 : 2 - (S ++ [Ty.num (.int t), Ty.num (.int t)]).length = 0 := by simp
    rw [h2]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num (.int t)]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp


def dtsOf (t : IntType) : List DefType := (defaultCheckers.types? {} (treeMod t []).types).getD []
def d0 (t : IntType) : DefType := (dtsOf t).headD default

def ctxOf (t : IntType) (body : List Instr) : Context :=
  moduleCtx (treeMod t body) (moduleCtx' (treeMod t body) (dtsOf t) [] [d0 t]) [] [] [] [] []

def bodyCtx (t : IntType) : Context :=
  (ctxOf t []).funcBody [Ty.num (.int t), Ty.num (.int t)] [Ty.num (.int t)] []

theorem types_eq (t : IntType) (body : List Instr) :
    defaultCheckers.types? {} (treeMod t body).types = some (dtsOf t) := by
  cases t <;> with_unfolding_all rfl

theorem fdts_eq (t : IntType) (body : List Instr) :
    (treeMod t body).funcs.mapM (fun f => ({ types := dtsOf t } : Context).type? f.type) =
      some [d0 t] := by
  cases t <;> with_unfolding_all rfl

theorem globals_eq (t : IntType) (body : List Instr) :
    defaultCheckers.globals? (moduleCtx' (treeMod t body) (dtsOf t) [] [d0 t]) [] = some [] := by
  cases t <;> with_unfolding_all rfl

theorem funcCheck_eq (t : IntType) (body : List Instr) :
    funcCheck tyOkC exprC (ctxOf t body) (Func.mk ⟨⟨0, by decide⟩⟩ [] body) (d0 t) =
      exprC (bodyCtx t) body [Ty.num (.int t)] := by
  cases t <;> with_unfolding_all rfl

theorem exports_eq (t : IntType) (body : List Instr) :
    ∃ xs, (treeMod t body).exports.mapM (defaultCheckers.export? (ctxOf t body)) = some xs := by
  cases t <;> exact ⟨_, by with_unfolding_all rfl⟩

theorem validate_treeMod (t : IntType) (body : List Instr)
    (hb : exprC (bodyCtx t) body [Ty.num (.int t)] = true) :
    (validate? (treeMod t body)).isSome := by
  obtain ⟨xs, hxs⟩ := exports_eq t body
  have hfunc : defaultCheckers.func = funcCheck tyOkC exprC := rfl
  unfold validate? checkModule?
  have himp : (treeMod t body).imports = [] := rfl
  have hfuncs : (treeMod t body).funcs = [Func.mk ⟨⟨0, by decide⟩⟩ [] body] := rfl
  have htags : (treeMod t body).tags = [] := rfl
  have hglob : (treeMod t body).globals = [] := rfl
  have htab : (treeMod t body).tables = [] := rfl
  have hmem : (treeMod t body).memories = [] := rfl
  have hdata : (treeMod t body).data = [] := rfl
  have helems : (treeMod t body).elems = [] := rfl
  have hstart : (treeMod t body).start = none := rfl
  have hctx : moduleCtx (treeMod t body) (moduleCtx' (treeMod t body) (dtsOf t) [] [d0 t])
      [] [] [] [] [] = ctxOf t body := rfl
  rw [types_eq]
  simp only [Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil, Option.pure_def]
  rw [fdts_eq]
  simp only [Option.bind_some, htags, List.mapM_nil]
  rw [hglob, globals_eq]
  simp only [Option.bind_some, htab, helems, List.mapM_nil, List.map_nil, hmem, hdata, hstart,
    hfuncs, hfunc, allPairs, List.all_nil, Option.all_none]
  simp only [Option.pure_def, Option.bind_some, Bool.true_and, hctx, funcCheck_eq, hb,
    ↓reduceIte, hxs]
  rfl


theorem bodyCtx_loc (t : IntType) (k : Fin 2) :
    (bodyCtx t).locals[k.val]? = some ⟨.set, Ty.num (.int t)⟩ := by
  obtain ⟨k, hk⟩ := k
  match k, hk with
  | 0, _ => cases t <;> with_unfolding_all rfl
  | 1, _ => cases t <;> with_unfolding_all rfl

theorem exprC_code (t : IntType) (e : OpTree) :
    exprC (bodyCtx t) (e.code t) [Ty.num (.int t)] = true := by
  have hres : resOk tyOkC (bodyCtx t).toTypeCtx [Ty.num (.int t)] = true := by
    cases t <;> with_unfolding_all rfl
  have hlo : localsOk (bodyCtx t) [] = true := by with_unfolding_all rfl
  have h := checkSeq_code (bodyCtx t) t (bodyCtx_loc t) hres hlo e [] (some [Ty.num (.int t)]) []
  rw [List.append_nil] at h
  unfold exprC checkExpr?
  rw [h]
  cases t <;> with_unfolding_all rfl


open Silmaril.Wasm.Wax.Full.Decompile.Fold in
def termOf (t : IntType) : OpTree → Term
  | .param k => .node (head (.localGet ⟨⟨k.val, by omega⟩⟩)) 0 [] []
  | .bin o a b => .node (head (.intBinOp t o)) 0 [termOf t a, termOf t b] []

open Silmaril.Wasm.Wax.Full.Decompile.Fold in
theorem foldSeq_code (C : Context) (t : IntType)
    (hloc : ∀ k : Fin 2, C.locals[k.val]? = some ⟨.set, Ty.num (.int t)⟩) :
    ∀ (e : OpTree) (S : List CValType) (stk : List Entry) (rest : List Instr),
      foldSeq Stack.oracle ⟨C, S, false⟩ stk (e.code t ++ rest) =
        foldSeq Stack.oracle ⟨C, S ++ [Ty.num (.int t)], false⟩ ((termOf t e, 1) :: stk) rest
  | .param k, S, stk, rest => by
    have hc := checkInstr_localGet C S ⟨⟨k.val, by omega⟩⟩ _ (hloc k)
    simp only [OpTree.code, List.singleton_append, foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, Nat.sub_zero, List.take_length,
      show C.initLocals [] = C from rfl]
    rfl
  | .bin o a b, S, stk, rest => by
    simp only [OpTree.code, List.append_assoc]
    rw [foldSeq_code C t hloc a, foldSeq_code C t hloc b]
    have hc := checkInstr_binOp C S t o
    simp only [foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, List.append_assoc, List.cons_append,
      List.nil_append, hc]
    have hs : List.take ((S ++ [Ty.num (.int t), Ty.num (.int t)]).length - 2)
        (S ++ [Ty.num (.int t), Ty.num (.int t)]) = S := by simp
    simp only [List.length_cons, List.length_nil, hs, show C.initLocals [] = C from rfl]
    rfl


theorem hasParams_wax : ∀ e : OpTree, Convert.hasParams e.wax = false
  | .param _ => rfl
  | .bin o _ _ => by cases o <;> rfl

open Silmaril.Wasm.Wax.Full in
theorem assemble_bin (tys : List Silmaril.Wasm.SubType) (d : Nat) (t : IntType) (o : IntBinOp)
    (A B : Instr Loc) (hA : Convert.hasParams A = false) (hB : Convert.hasParams B = false) :
    Convert.assemble tys d (.intBinOp t o) 0 [([], A, []), ([], B, [])] [] =
      .ok ([], binBody o A B, []) := by
  simp only [Convert.assemble, Convert.capacity]
  simp [hA, hB, Convert.needsUnfoldable]
  cases o <;> rfl

theorem term_wax (tys : List Silmaril.Wasm.SubType) (d : Nat) (t : IntType) :
    ∀ e : OpTree, Convert.term tys d (termOf t e) = .ok ([], e.wax, [])
  | .param k => by
    simp only [termOf, Convert.term, Convert.terms, Convert.forests]
    rfl
  | .bin o a b => by
    simp only [termOf, Convert.term, Convert.terms, Convert.forests, term_wax tys d t a,
      term_wax tys d t b]
    simp only [bind, Except.bind, pure, Except.pure]
    exact assemble_bin tys d t o _ _ (hasParams_wax a) (hasParams_wax b)


theorem forest_term (tys : List Silmaril.Wasm.SubType) (d : Nat) (t : IntType) (e : OpTree) :
    Convert.forest tys d [termOf t e] = .ok ([e.wax], []) := by
  simp only [Convert.forest, Convert.terms, term_wax]
  rfl

open Silmaril.Wasm.Wax.Full.Decompile.Fold in
theorem foldModule_tree (t : IntType) (e : OpTree) :
    Stack.foldModule? (treeMod t (e.code t)) = some [[termOf t e]] := by
  have hm : Stack.moduleContext? (treeMod t (e.code t)) = some (ctxOf t (e.code t)) := by
    cases t <;> with_unfolding_all rfl
  have hs : Stack.funcState? (ctxOf t (e.code t)) (Func.mk ⟨⟨0, by decide⟩⟩ [] (e.code t)) =
      some ⟨bodyCtx t, [], false⟩ := by
    cases t <;> with_unfolding_all rfl
  have hf := foldSeq_code (bodyCtx t) t (bodyCtx_loc t) e [] [] []
  rw [List.append_nil] at hf
  unfold Stack.foldModule?
  rw [hm]
  simp only [Option.bind_eq_bind, Option.bind_some]
  show ([Func.mk ⟨⟨0, by decide⟩⟩ [] (e.code t)].mapM (Stack.foldFunc? (ctxOf t (e.code t)))) = _
  simp only [List.mapM_cons, List.mapM_nil, Stack.foldFunc?, hs, Option.map_some, fold, hf]
  rfl

theorem funcs_tree (t : IntType) (e : OpTree) :
    (((treeMod t (e.code t)).funcs.zip [[termOf t e]]).zipIdx.mapM
      fun (x : (Func × List Fold.Term) × Nat) =>
        Convert.funcField (treeMod t (e.code t)) (0 + x.2) x.1.1 x.1.2) = .ok [treeField t e] := by
  show ([((Func.mk ⟨⟨0, by decide⟩⟩ [] (e.code t), [termOf t e]), 0)].mapM _) = _
  simp only [List.mapM_cons, List.mapM_nil, Nat.zero_add]
  unfold Convert.funcField
  rw [forest_term]
  cases t <;> with_unfolding_all rfl

theorem decompile_tree (t : IntType) (e : OpTree) :
    Convert.decompile (treeMod t (e.code t)) = .ok (treeAst t e) := by
  obtain ⟨v, hv⟩ := Input.ofModule_ok_iff.mpr
    (validate?_isSome_iff.mp (validate_treeMod t _ (exprC_code t e)))
  have hnfi : (treeMod t (e.code t)).importedFunctions = [] := rfl
  have himp : (treeMod t (e.code t)).imports = [] := rfl
  have hglob : (treeMod t (e.code t)).globals = [] := rfl
  have hstart : (treeMod t (e.code t)).start = none := rfl
  have hlow : Convert.loweredExports (treeMod t (e.code t)) 0 0 = (treeMod t (e.code t)).exports := by
    cases t <;> with_unfolding_all rfl
  have htypes : (treeMod t (e.code t)).types.zipIdx.mapM (fun (r, i) => Convert.typeField i r) =
      .ok ((treeAst t e).take 1) := by
    cases t <;> with_unfolding_all rfl
  have hmem : (treeMod t (e.code t)).memories = [] := rfl
  have hempty : ((treeMod t (e.code t)).tables.isEmpty &&
      (treeMod t (e.code t)).data.isEmpty && (treeMod t (e.code t)).elems.isEmpty &&
      (treeMod t (e.code t)).tags.isEmpty) = true := rfl
  unfold Convert.decompile
  simp only [hv, foldModule_tree, hnfi, himp, hglob, hstart, List.length_nil, List.filter_nil,
    hlow, beq_self_eq_true, htypes, hempty,
    hmem, List.zipIdx_nil, List.map_nil, List.append_nil]
  simp only [bind, Except.bind, pure, Except.pure, List.foldlM_nil, List.mapM_nil]
  rw [funcs_tree]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeP
