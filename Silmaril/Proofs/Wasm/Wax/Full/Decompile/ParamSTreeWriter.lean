module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeResolve.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms

@[expose] public section

/-! # Proofs: the production writer on `STree` bodies

Every fact is an induction on the tree, through `OneFuncWriter`'s public instruction-level
lemmas and the Core grammar's constructors. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWriter

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

theorem stBcode_ne : ∀ e : STree, (stBcode e).isEmpty = false
  | .local _ => rfl
  | .bin o a b => by simp [stBcode]
  | .blk _ => rfl
  | .ite c a b => by simp [stBcode]

theorem hasHints_stBcode : ∀ e : STree, Binary.hasHints (stBcode e) = false
  | .local k => by simp [stBcode, Binary.hasHints, preorderList, Instr.preorder]
  | .bin o a b => by
    simp only [stBcode, hasHints_append, hasHints_stBcode a, hasHints_stBcode b]
    simp [Binary.hasHints, preorderList, Instr.preorder]
  | .blk e => by
    have h := hasHints_stBcode e
    simp only [Binary.hasHints] at h
    simp [stBcode, Binary.hasHints, preorderList, Instr.preorder, h]
  | .ite c a b => by
    have ha := hasHints_stBcode a; have hb := hasHints_stBcode b
    simp only [stBcode, hasHints_append, hasHints_stBcode c]
    simp only [Binary.hasHints] at ha hb
    simp [Binary.hasHints, preorderList, Instr.preorder, ha, hb]

theorem attach_stBcode : ∀ (e : STree) (n : Nat), (attachList [] (stBcode e) n).1 = stBcode e
  | .local k, n => by simp [stBcode, attachList, attachInstr, hintAt]
  | .bin o a b, n => by
    simp only [stBcode, attachList_append, attach_stBcode a, attach_stBcode b]
    simp [attachList, attachInstr, hintAt]
  | .blk e, n => by
    simp [stBcode, attachList, attachInstr, hintAt, attach_stBcode e]
  | .ite c a b, n => by
    simp only [stBcode, attachList_append, attach_stBcode c]
    simp [attachList, attachInstr, hintAt, attach_stBcode a, attach_stBcode b]

theorem attachHints_stBcode (e : STree) : attachHints [] (stBcode e) = .ok (stBcode e) := by
  unfold attachHints
  simp [attach_stBcode e]

theorem emits_stBcode : ∀ e : STree,
    Binary.Decode.Emits (Binary.instrs (stBcode e)) (stBytes e)
  | .local k => by
    simpa [stBcode, stBytes] using
      emits_instrs_cons (emits_localGet_lt (k := k.val) (by omega)) emits_instrs_nil
  | .bin o a b => by
    have h := emits_instrs_append (emits_instrs_append (emits_stBcode a) (emits_stBcode b))
      (emits_instrs_cons (emits_binOp o) emits_instrs_nil)
    simpa [stBcode, stBytes] using h
  | .blk e => by
    simpa [stBcode, stBytes] using
      emits_instrs_cons (emits_block (emits_stBcode e)) emits_instrs_nil
  | .ite c a b => by
    have h := emits_instrs_append (emits_stBcode c)
      (emits_instrs_cons (emits_if (emits_stBcode a) (emits_stBcode b) (stBcode_ne b))
        emits_instrs_nil)
    simpa [stBcode, stBytes, List.append_assoc] using h

theorem emits_stBody (e : STree) :
    Binary.Decode.Emits (Binary.expr (stBcode e)) (stBodyBytes e) :=
  emits_expr (emits_stBcode e)

theorem frag_stBcode : ∀ e : STree, Binary.CoreGrammar.Frag.list (stBcode e) = true
  | .local k => by simp [stBcode, Binary.CoreGrammar.Frag.list, Binary.CoreGrammar.Frag.instr]
  | .bin o a b => by
    have ha := frag_stBcode a; have hb := frag_stBcode b
    simp [stBcode, Binary.CoreGrammar.Frag.list_append, ha, hb, Binary.CoreGrammar.Frag.list,
      Binary.CoreGrammar.Frag.instr]
  | .blk e => by
    simp [stBcode, Binary.CoreGrammar.Frag.list, Binary.CoreGrammar.Frag.instr,
      Binary.CoreGrammar.Frag.blockType, Binary.CoreGrammar.Frag.valType, frag_stBcode e]
  | .ite c a b => by
    simp [stBcode, Binary.CoreGrammar.Frag.list_append, frag_stBcode c, Binary.CoreGrammar.Frag.list,
      Binary.CoreGrammar.Frag.instr, Binary.CoreGrammar.Frag.blockType,
      Binary.CoreGrammar.Frag.valType, frag_stBcode a, frag_stBcode b]

/-- The body grammar, from the general fragment theorem `CoreGrammar.expr_core` and resolve's
projection `core_st`: the writer's bytes are determined, so they are the ones `expr_core`
gives. No grammar induction specific to `STree` is needed. -/
theorem stBody_grammar (e : STree) :
    Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all (stBodyBytes e)
      (stCode e) := by
  obtain ⟨b, he, hg⟩ := Binary.CoreGrammar.expr_core (F := Silmaril.Wasm.Binary.Core.Forms.all)
    (frag_stBcode e) (core_st e)
  rwa [emits_det he (emits_stBody e)] at hg

theorem dataIdxs_stCode : ∀ e : STree, Silmaril.Wasm.Binary.Core.Expr.dataIdxs (stCode e) = []
  | .local k => by
    simp [stCode, Silmaril.Wasm.Binary.Core.Expr.dataIdxs, Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .bin o a b => by
    have ha := dataIdxs_stCode a; have hb := dataIdxs_stCode b
    simp only [Silmaril.Wasm.Binary.Core.Expr.dataIdxs] at ha hb ⊢
    simp [stCode, ha, hb, Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .blk e => by
    have he := dataIdxs_stCode e
    simp only [Silmaril.Wasm.Binary.Core.Expr.dataIdxs, List.flatMap_eq_nil_iff] at he
    simp [stCode, Silmaril.Wasm.Binary.Core.Expr.dataIdxs, Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
    exact he
  | .ite c a b => by
    have hc := dataIdxs_stCode c; have ha := dataIdxs_stCode a; have hb := dataIdxs_stCode b
    simp only [Silmaril.Wasm.Binary.Core.Expr.dataIdxs, List.flatMap_eq_nil_iff] at hc ha hb
    simp [stCode, Silmaril.Wasm.Binary.Core.Expr.dataIdxs, Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
    exact ⟨hc, ha, hb⟩

theorem stBytes_length : ∀ e : STree, (stBytes e).length = stLen e
  | .local _ => rfl
  | .bin o a b => by simp [stBytes, stLen, stBytes_length a, stBytes_length b]; omega
  | .blk e => by simp [stBytes, stLen, stBytes_length e]
  | .ite c a b => by
    simp [stBytes, stLen, stBytes_length c, stBytes_length a, stBytes_length b]; omega

theorem stOut_writer {e : STree} (hsz : stLen e + 8 < 2 ^ 32) :
    Binary.outputBytes (stOut e) = .ok ⟨(frameBytes (stBodyBytes e)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Encodes (frameBytes (stBodyBytes e)) (treeMod .i32 (stCode e)) ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (stBodyBytes e)).toArray⟩ =
        .ok (treeMod .i32 (stCode e)) ∧
      Silmaril.Wasm.Binary.Core.decode? ⟨(frameBytes (stBodyBytes e)).toArray⟩ =
        some (treeMod .i32 (stCode e)) := by
  have hl : (stBodyBytes e).length + 7 < 2 ^ 32 := by
    simp [stBodyBytes, stBytes_length]; omega
  exact writer_core (emits_stBody e) (hasHints_stBcode e) (attachHints_stBcode e)
    (codeContent_length_lt hl) (stBody_grammar e) (dataIdxs_stCode e)

theorem stLowered_writer (o : Resolve.Options) {e : STree} (hsz : stLen e + 8 < 2 ^ 32) :
    Resolve.module_ o (oneFuncLowered .i32 (stTcode e)) = .ok (stOut e) ∧
      Binary.outputBytes (stOut e) = .ok ⟨(frameBytes (stBodyBytes e)).toArray⟩ ∧
      Bridge.encodeChecked (stOut e) = .ok ⟨(frameBytes (stBodyBytes e)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (stBodyBytes e)).toArray⟩ =
        .ok (treeMod .i32 (stCode e)) := by
  have hl : (stBodyBytes e).length + 7 < 2 ^ 32 := by
    simp [stBodyBytes, stBytes_length]; omega
  obtain ⟨hw, -, hD, -⟩ := stOut_writer hsz
  exact ⟨resolve_stLowered o e, hw,
    encodeChecked_oneFuncOut (emits_stBody e) (hasHints_stBcode e) (attachHints_stBcode e)
      (codeContent_length_lt hl) (stBody_grammar e) (dataIdxs_stCode e) (toCoreModule_stPayload e),
    hD⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWriter
