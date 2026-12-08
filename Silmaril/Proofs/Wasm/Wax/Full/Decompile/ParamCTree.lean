module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
public import Silmaril.Wasm.Wax.Full.Decompile.Stack.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTree
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTwo
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNum

@[expose] public section

/-! # Proofs: production decompile of every operator tree with constant leaves

This is the operator-tree proof (`ParamOpTree`) with one more leaf case in each of its three
inductions: validation (`checkSeq_ccode`), the typed fold (`foldSeq_ccode`) and term conversion
(`term_cwax`).

* A constant is a numeric atom: `checkInstr` accepts `t.const b` on any stack, pushing `t`.
* `Convert.node` writes it as `Convert.intLit t b`. `intLit_eq_litWax` identifies that with the
  explicit `litWax t b`, using the literal lemmas of the two-constant and numeric profiles.

The module-level facts (context, validation reduction, function state, export order, type field)
are reused from `ParamOpTree`, because they do not depend on the body. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeP

/-- The production literal printer agrees with the explicit `litWax`. -/
theorem intLit_eq_litWax : ∀ (t : IntType) (b : BitVec t.width), Convert.intLit t b = litWax t b
  | .i32, b => Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.intLit_i32_signed b
  | .i64, b => Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.intLit_i64 b

theorem checkInstr_const (C : Context) (S : List CValType) (t : IntType) (b : BitVec t.width) :
    checkInstr atomC tyOkC C S (.intConst t b) = some (.normal 0 [] [Ty.num (.int t)]) := by
  have hp : parametricCheck? (@tyOkC C.toTypeCtx) C S (.intConst t b) = none := rfl
  simp only [checkInstr, directStep, atomC, atomicA?, hp, numericCheck?, numericType?,
    Option.bind_some, finishCheck, popOk_nil]
  rfl

theorem checkSeq_ccode (C : Context) (t : IntType)
    (hloc : ∀ k : Fin 2, C.locals[k.val]? = some ⟨.set, Ty.num (.int t)⟩)
    (hres : resOk tyOkC C.toTypeCtx [Ty.num (.int t)] = true) (hlo : localsOk C [] = true) :
    ∀ (c : CTree t) (S : List CValType) (g : Option (List CValType)) (rest : List Instr),
      checkSeq atomC tyOkC C S false g (c.code ++ rest) =
        checkSeq atomC tyOkC C (S ++ [Ty.num (.int t)]) false g rest
  | .param k, S, g, rest => by
    simp only [CTree.code, List.singleton_append, checkSeq, padFor, Bool.false_eq_true,
      ↓reduceIte, padStack_zero]
    rw [checkInstr_localGet C S ⟨⟨k.val, by omega⟩⟩ _ (hloc k)]
    simp only [hlo, hres, Bool.and_self, ↓reduceIte, Nat.sub_zero, List.take_length]
    rw [show C.initLocals [] = C from rfl]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num (.int t)]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  | .lit b, S, g, rest => by
    simp only [CTree.code, List.singleton_append, checkSeq, padFor, Bool.false_eq_true,
      ↓reduceIte, padStack_zero]
    rw [checkInstr_const C S t b]
    simp only [hlo, hres, Bool.and_self, ↓reduceIte, Nat.sub_zero, List.take_length]
    rw [show C.initLocals [] = C from rfl]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num (.int t)]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  | .bin o a b, S, g, rest => by
    simp only [CTree.code, List.append_assoc]
    rw [checkSeq_ccode C t hloc hres hlo a, checkSeq_ccode C t hloc hres hlo b]
    simp only [checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
      padStack_zero, List.append_assoc, List.cons_append, List.nil_append]
    rw [checkInstr_binOp C S t o]
    simp only [hlo, hres, Bool.and_self, ↓reduceIte]
    have hs : List.take ((S ++ [Ty.num (.int t), Ty.num (.int t)]).length - 2)
        (S ++ [Ty.num (.int t), Ty.num (.int t)]) = S := by simp
    rw [show C.initLocals [] = C from rfl, hs]
    have h2 : 2 - (S ++ [Ty.num (.int t), Ty.num (.int t)]).length = 0 := by simp
    rw [h2]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num (.int t)]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp

theorem exprC_ccode (t : IntType) (c : CTree t) :
    exprC (bodyCtx t) c.code [Ty.num (.int t)] = true := by
  have hres : resOk tyOkC (bodyCtx t).toTypeCtx [Ty.num (.int t)] = true := by
    cases t <;> with_unfolding_all rfl
  have hlo : localsOk (bodyCtx t) [] = true := by with_unfolding_all rfl
  have h := checkSeq_ccode (bodyCtx t) t (bodyCtx_loc t) hres hlo c [] (some [Ty.num (.int t)]) []
  rw [List.append_nil] at h
  unfold exprC checkExpr?
  rw [h]
  cases t <;> with_unfolding_all rfl

open Silmaril.Wasm.Wax.Full.Decompile.Fold in
def ctermOf {t : IntType} : CTree t → Term
  | .param k => .node (head (.localGet ⟨⟨k.val, by omega⟩⟩)) 0 [] []
  | .lit b => .node (head (.intConst t b)) 0 [] []
  | .bin o a b => .node (head (.intBinOp t o)) 0 [ctermOf a, ctermOf b] []

open Silmaril.Wasm.Wax.Full.Decompile.Fold in
theorem foldSeq_ccode (C : Context) (t : IntType)
    (hloc : ∀ k : Fin 2, C.locals[k.val]? = some ⟨.set, Ty.num (.int t)⟩) :
    ∀ (c : CTree t) (S : List CValType) (stk : List Entry) (rest : List Instr),
      foldSeq Stack.oracle ⟨C, S, false⟩ stk (c.code ++ rest) =
        foldSeq Stack.oracle ⟨C, S ++ [Ty.num (.int t)], false⟩ ((ctermOf c, 1) :: stk) rest
  | .param k, S, stk, rest => by
    have hc := checkInstr_localGet C S ⟨⟨k.val, by omega⟩⟩ _ (hloc k)
    simp only [CTree.code, List.singleton_append, foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, Nat.sub_zero, List.take_length,
      show C.initLocals [] = C from rfl]
    rfl
  | .lit b, S, stk, rest => by
    have hc := checkInstr_const C S t b
    simp only [CTree.code, List.singleton_append, foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, Nat.sub_zero, List.take_length,
      show C.initLocals [] = C from rfl]
    rfl
  | .bin o a b, S, stk, rest => by
    simp only [CTree.code, List.append_assoc]
    rw [foldSeq_ccode C t hloc a, foldSeq_ccode C t hloc b]
    have hc := checkInstr_binOp C S t o
    simp only [foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, List.append_assoc, List.cons_append,
      List.nil_append, hc]
    have hs : List.take ((S ++ [Ty.num (.int t), Ty.num (.int t)]).length - 2)
        (S ++ [Ty.num (.int t), Ty.num (.int t)]) = S := by simp
    simp only [List.length_cons, List.length_nil, hs, show C.initLocals [] = C from rfl]
    rfl

theorem hasParams_litWax : ∀ (t : IntType) (b : BitVec t.width), Convert.hasParams (litWax t b) = false
  | .i32, b => by
    show Convert.hasParams (signed (decide (b.toInt < 0)) (.int (toString b.toInt.natAbs))) = false
    unfold signed; split <;> rfl
  | .i64, b => rfl

theorem hasParams_cwax {t : IntType} : ∀ c : CTree t, Convert.hasParams c.wax = false
  | .param _ => rfl
  | .lit b => hasParams_litWax t b
  | .bin o _ _ => by cases o <;> rfl

theorem term_cwax (tys : List Silmaril.Wasm.SubType) (d : Nat) (t : IntType) :
    ∀ c : CTree t, Convert.term tys d (ctermOf c) = .ok ([], c.wax, [])
  | .param k => by
    simp only [ctermOf, Convert.term, Convert.terms, Convert.forests]
    rfl
  | .lit b => by
    simp only [ctermOf, Convert.term, Convert.terms, Convert.forests, CTree.wax,
      ← intLit_eq_litWax]
    rfl
  | .bin o a b => by
    simp only [ctermOf, Convert.term, Convert.terms, Convert.forests, term_cwax tys d t a,
      term_cwax tys d t b]
    simp only [bind, Except.bind, pure, Except.pure]
    exact assemble_bin tys d t o _ _ (hasParams_cwax a) (hasParams_cwax b)

theorem forest_cterm (tys : List Silmaril.Wasm.SubType) (d : Nat) (t : IntType) (c : CTree t) :
    Convert.forest tys d [ctermOf c] = .ok ([c.wax], []) := by
  simp only [Convert.forest, Convert.terms, term_cwax]
  rfl

open Silmaril.Wasm.Wax.Full.Decompile.Fold in
theorem foldModule_ctree (t : IntType) (c : CTree t) :
    Stack.foldModule? (treeMod t c.code) = some [[ctermOf c]] := by
  have hm : Stack.moduleContext? (treeMod t c.code) = some (ctxOf t c.code) := by
    cases t <;> with_unfolding_all rfl
  have hs : Stack.funcState? (ctxOf t c.code) (Func.mk ⟨⟨0, by decide⟩⟩ [] c.code) =
      some ⟨bodyCtx t, [], false⟩ := by
    cases t <;> with_unfolding_all rfl
  have hf := foldSeq_ccode (bodyCtx t) t (bodyCtx_loc t) c [] [] []
  rw [List.append_nil] at hf
  unfold Stack.foldModule?
  rw [hm]
  simp only [Option.bind_eq_bind, Option.bind_some]
  show ([Func.mk ⟨⟨0, by decide⟩⟩ [] c.code].mapM (Stack.foldFunc? (ctxOf t c.code))) = _
  simp only [List.mapM_cons, List.mapM_nil, Stack.foldFunc?, hs, Option.map_some, fold, hf]
  rfl

theorem funcs_ctree (t : IntType) (c : CTree t) :
    (((treeMod t c.code).funcs.zip [[ctermOf c]]).zipIdx.mapM
      fun (x : (Func × List Fold.Term) × Nat) =>
        Convert.funcField (treeMod t c.code) (0 + x.2) x.1.1 x.1.2) = .ok ((ctreeAst t c).drop 1) := by
  show ([((Func.mk ⟨⟨0, by decide⟩⟩ [] c.code, [ctermOf c]), 0)].mapM _) = _
  simp only [List.mapM_cons, List.mapM_nil, Nat.zero_add]
  unfold Convert.funcField
  rw [forest_cterm]
  cases t <;> with_unfolding_all rfl

theorem decompile_ctree (t : IntType) (c : CTree t) :
    Convert.decompile (treeMod t c.code) = .ok (ctreeAst t c) := by
  obtain ⟨v, hv⟩ := Input.ofModule_ok_iff.mpr
    (validate?_isSome_iff.mp (validate_treeMod t _ (exprC_ccode t c)))
  have hnfi : (treeMod t c.code).importedFunctions = [] := rfl
  have himp : (treeMod t c.code).imports = [] := rfl
  have hglob : (treeMod t c.code).globals = [] := rfl
  have hstart : (treeMod t c.code).start = none := rfl
  have hlow : Convert.loweredExports (treeMod t c.code) 0 0 = (treeMod t c.code).exports := by
    cases t <;> with_unfolding_all rfl
  have htypes : (treeMod t c.code).types.zipIdx.mapM (fun (r, i) => Convert.typeField i r) =
      .ok ((ctreeAst t c).take 1) := by
    cases t <;> with_unfolding_all rfl
  have hmem : (treeMod t c.code).memories = [] := rfl
  have hempty : ((treeMod t c.code).tables.isEmpty &&
      (treeMod t c.code).data.isEmpty && (treeMod t c.code).elems.isEmpty &&
      (treeMod t c.code).tags.isEmpty) = true := rfl
  unfold Convert.decompile
  simp only [hv, foldModule_ctree, hnfi, himp, hglob, hstart, List.length_nil, List.filter_nil,
    hlow, beq_self_eq_true, htypes, hempty,
    hmem, List.zipIdx_nil, List.map_nil, List.append_nil]
  simp only [bind, Except.bind, pure, Except.pure, List.foldlM_nil, List.mapM_nil]
  rw [funcs_ctree]
  rfl

theorem code_toC {t : IntType} : ∀ e : OpTree, (e.toC : CTree t).code = e.code t
  | .param _ => rfl
  | .bin o a b => by simp only [OpTree.toC, CTree.code, OpTree.code, code_toC a, code_toC b]

theorem wax_toC {t : IntType} : ∀ e : OpTree, (e.toC : CTree t).wax = e.wax
  | .param _ => rfl
  | .bin o a b => by simp only [OpTree.toC, CTree.wax, OpTree.wax, wax_toC a, wax_toC b]

theorem ast_toC (t : IntType) (e : OpTree) : ctreeAst t e.toC = treeAst t e := by
  simp only [ctreeAst, treeAst, treeField, wax_toC]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeP
