module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainI64.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFunc.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.I64BodyElab.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseI64.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ResolveI64.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
import Silmaril.Wasm.Wax.Full.LexInt.Lit.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncode.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Defs
import Silmaril.Wasm.Binary.Core.Canonical.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainI64

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainI64
open Silmaril.Wasm.Validation

private def symbolic (b : BitVec 64) : List Target.TInstr :=
  [.const (.i64 (Literal.intSpelling b))]

private theorem literalAt (b : BitVec 64) (i : Instr Loc)
    (hi : relocInstr Loc.dummy i = Convert.intLit .i64 b) :
    ∃ lo lop li lc, i = i64LitAt b lo lop li lc := by
  change relocInstr Loc.dummy i = i64LitAt b Loc.dummy Loc.dummy Loc.dummy Loc.dummy at hi
  unfold i64LitAt at hi
  obtain ⟨v, lc, rfl, hv⟩ := cast_i64_inv hi
  unfold intLitAt64 at hv
  split at hv
  · rename_i neg
    obtain ⟨lo, lop, li, rfl⟩ := ConstReloc.neg_inv hv
    exact ⟨lo, lop, li, lc, by simp [i64LitAt, intLitAt64, neg]⟩
  · rename_i nonneg
    obtain ⟨lo, rfl⟩ := ConstReloc.int_inv hv
    exact ⟨lo, lo, lo, lc, by simp [i64LitAt, intLitAt64, nonneg]⟩

private theorem lowers (ms : List Wasm.MemoryType) (b : BitVec 64) :
    MemPlainFunc.Lowers ms .i64 (Convert.intLit .i64 b) (symbolic b) := by
  intro i hi refs env _ lf
  obtain ⟨lo, lop, li, lc, rfl⟩ := literalAt b i hi
  refine ⟨_, _, elabFuncWith_constI64 refs env b lo lop li lc lf, ?_⟩
  intro L info st
  exact lowerWith_typedI64Lit (Lower.lanesWith L) ⟨constI64ElabFinalStore, info⟩ st
    b ⟨.neg, lop⟩ ⟨#[1], lo⟩ ⟨#[1], li⟩ ⟨#[2], lc⟩ {} {} {} rfl rfl rfl
    (constI64_valType_leaf b lo li info)

private theorem resolves (ms : List Wasm.MemoryType) (b : BitVec 64) :
    MemPlainFunc.Resolves ms (symbolic b) [.const (.i64 b.toNat.toUInt64)] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro env _ labels
  have hc : Resolve.const (.i64 (Literal.intSpelling b)) = .ok (.i64 b.toNat.toUInt64) := by
    simp [Resolve.const, Literal.intBits_intSpelling (by decide) b, bind, Except.bind, pure, Except.pure]
  simp only [symbolic, Resolve.instrs, Resolve.instr, Resolve.plain, hc]
  rfl

public theorem located (ms : List Wasm.MemoryType) (b : BitVec 64)
    (hv : ∀ mt ∈ ms, mt.Valid) (p : Module Loc) (hp : relocModule Loc.dummy p = ast ms b) :
    ∃ t o, Lower.lowerModule p = .ok t ∧ Resolve.module_ {} t = .ok o ∧
      o.payload = payload ms b ∧ RoundTrip.compileCore p = .ok (core ms b) :=
  MemPlainFunc.located ms .i64 (Convert.intLit .i64 b) (symbolic b) [.const (.i64 b.toNat.toUInt64)]
    [.intConst .i64 b] hv (lowers ms b) (resolves ms b) (by
      simp only [Bridge.toCoreInstrs, Bridge.toCoreInstr, toUInt64_toNat_toBitVec]
      rfl) p hp

public theorem validate (ms : List Wasm.MemoryType) (b : BitVec 64)
    (hv : ∀ mt ∈ ms, mt.Valid) : validate? (core ms b) = some ⟨[], []⟩ := by
  have hm : ms.all memCheck = true := by
    simpa [List.all_eq_true, memCheck, memTypeCheck] using hv
  simp [validate?, checkModule?, core, MemPlainFunc.core, defaultCheckers, hm, allPairs]
  with_unfolding_all rfl

public theorem decompile (ms : List Wasm.MemoryType) (b : BitVec 64)
    (hv : ∀ mt ∈ ms, mt.Valid) : Convert.decompile (core ms b) = .ok (ast ms b) := by
  have ho : ∃ v, Input.ofModule (core ms b) = .ok v := by
    unfold Input.ofModule
    split
    · exact ⟨_, rfl⟩
    · rename_i h; rw [validate ms b hv] at h; cases h
  obtain ⟨v, hi⟩ := ho
  let term : Fold.Term := .node (.intConst .i64 b) 0 [] []
  have hf : Stack.foldModule? (core ms b) = some [[term]] := by with_unfolding_all rfl
  have hfun : Convert.funcField (core ms b) 0 ⟨⟨⟨0, by decide⟩⟩, [], [.intConst .i64 b]⟩ [term] =
      .ok (MemPlainFunc.fnDecl .i64 (Convert.intLit .i64 b)) := by with_unfolding_all rfl
  have hty : (core ms b).types.zipIdx.mapM (fun (r, i) => Convert.typeField i r) =
      .ok [MemPlainFunc.typeDecl .i64] := by with_unfolding_all rfl
  unfold Convert.decompile
  simp only [hi, hf, show (core ms b).importedFunctions = [] from rfl,
    show (core ms b).imports = [] from rfl, List.length_nil, List.filter_nil, hty]
  simp [core, ast, MemPlainFunc.core, MemPlainFunc.ast, bind, Except.bind, pure, Except.pure] at hfun ⊢
  rw [hfun]; simp [Convert.memField, Convert.exportAttrs, Convert.loweredExports]

open Silmaril.Wasm.Wax.Full.LexInt Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

private theorem literal_eq (b : BitVec 64) : litWax .i64 b = Convert.intLit .i64 b := by
  exact (intLit_eq_litWax .i64 b).symm

/-- The literal cursor needs six expression steps for parentheses, ascription and optional sign.
The enclosing field has at least this much budget even for the five-token positive spelling. -/
private theorem bodyCursor (b : BitVec 64) :
    MemPlainFuncSource.BodyCursor 6 (leafKinds .i64 Render.pStmt b) (Convert.intLit .i64 b) := by
  intro ts i n r hn h
  have hlen : 5 ≤ (leafKinds .i64 Render.pStmt b).length := by
    simp only [leafKinds, signedKinds]
    split <;> simp
  have hn' : n - 6 + 6 = n := by omega
  have hkind : leafKinds .i64 Render.pStmt b = CTreeParse.i64LitKinds (decide (b.toInt < 0)) b := by
    simp only [leafKinds, signedKinds, CTreeParse.i64LitKinds, litNeg, litDigits, decide_eq_true_eq,
      List.singleton_append, List.append_assoc]
    split <;> split <;> first | rfl | contradiction
  obtain ⟨y, hy, hw⟩ := CTreeParse.expr_i64_lit (n := n - 6) (b := b)
    (u := .semi) (by simpa only [← hkind] using h) (.inl (by simp))
  rw [← hkind, hn'] at hy
  have hs := fdrop_add h
  simp only [leafKinds, List.cons_append] at h
  have seq := StmtListParse.stmtSeq_cons_lit h (.inr (.inl rfl)) hy (.inl rfl) (by omega) hs
    StmtListParse.stmtSeq_nil
  exact ⟨y, StmtListParse.stmtList_seq seq (fdrop_succ hs), hw.trans (literal_eq b)⟩

private theorem literal_ascii (b : BitVec 64) :
    ∀ c ∈ leafText .i64 Render.pStmt b, c.toNat < 128 := by
  have digits : ∀ c ∈ (litDigits b).toList, c.toNat < 128 := by
    intro c hc
    rw [litDigits, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, String.toList_ofList] at hc
    exact (MemPlainFuncSource.digit _ c hc).2
  simp only [leafText, signedChars, List.forall_mem_cons, List.forall_mem_append]
  refine ⟨by decide, ⟨?_, digits⟩, by decide⟩
  split <;> decide

public theorem text (ms : List Wasm.MemoryType) (b : BitVec 64) :
    ∃ s p, Render.render (ast ms b) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = ast ms b := by
  let txt := String.ofList (leafText .i64 Render.pStmt b)
  have hr := render_litWax 1 Render.pStmt .i64 b
  rw [literal_eq] at hr
  refine MemPlainFuncSource.readback ms .i64 (Convert.intLit .i64 b) txt
    (leafKinds .i64 Render.pStmt b) '(' (by decide) ?_ ?_ ?_ 6 ?_ (bodyCursor b) ?_
  · simp [txt, leafText]
  · simpa [txt] using literal_ascii b
  · intro src pre post h
    simp only [txt, String.toList_ofList] at h ⊢
    exact seg_leaf .i64 Render.pStmt b h ⟨.inr (.inr (.inr rfl)), fun h => by cases h⟩
  · simp only [leafKinds, signedKinds]; split <;> simp
  · have hblock : Render.startsWithBlock (Convert.intLit .i64 b) = false := by
      rw [← literal_eq]
      simp only [litWax, ascribed, signed, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.startsWithBlock]
      split <;> rfl
    simp [Render.stmts, hr, hblock, bind, Except.bind, pure, Except.pure]
    apply String.ext; simp [Render.indent, txt]

public theorem pipeline (ms : List Wasm.MemoryType) (b : BitVec 64) (hv : ∀ mt ∈ ms, mt.Valid) :
    RoundTrip.pipeline (core ms b) = .ok (core ms b) := by
  obtain ⟨s, p, hr, hp, hw⟩ := text ms b
  obtain ⟨_, _, _, _, _, hc⟩ := located ms b hv p hw
  simpa [RoundTrip.pipeline, RoundTrip.sourcePrefix, decompile ms b hv, hr, hp,
    bind, Except.bind, Except.mapError] using hc

open Silmaril.Wasm.Binaryen.Exe Silmaril.Wasm.Binary.Core

private theorem encodeMemories (ms : List Wasm.MemoryType) (hv : ∀ mt ∈ ms, mt.Valid) :
    encList encMemory ms = .ok (ms.flatMap MemPlain.memBytes) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [encList, MemPlain.encMemory_memBytes m (hv m (by simp)),
      ih (fun t ht => hv t (by simp [ht]))]
    rfl

private theorem codeSection (ms : List Wasm.MemoryType) (b : BitVec 64) :
    ∃ co sec, encVec encCode (core ms b).funcs = .ok co ∧ encSection 10 1 co = .ok sec := by
  obtain ⟨e, he, hlen⟩ := encExpr_xtree_bound (.int .i64 b) rfl
  have he' : encExpr [.intConst .i64 b] = .ok e := he
  have hlen' : e.length ≤ 12 := by simpa [xBound, sConstBound] using hlen
  have hn : (0 :: e).length < 2 ^ 32 := by simp; omega
  let entry := encU (0 :: e).length ++ (0 :: e)
  have hco : encVec encCode (core ms b).funcs = .ok (1 :: entry) := by
    simp only [core, MemPlainFunc.core, encVec, encList, encCode, Wasm.Func.locals, Wasm.Func.body,
      List.length_nil, List.length_singleton, show 0 < 2 ^ 32 by decide, ↓reduceIte,
      show encU32 1 = .ok [1] by cbv, show encLocals [] = .ok [0] by cbv, he',
      bind, Except.bind, pure, Except.pure, List.singleton_append, List.append_nil, entry]
    rw [encU32, ite_eq_left hn]
    rfl
  have hc : (1 :: entry).length < 2 ^ 32 := by
    have hp : (encU (0 :: e).length).length ≤ 5 := by
      have hp := idx_encU_le_five (0 :: e).length
      change (encU ((0 :: e).length % (2 ^ 32))).length ≤ 5 at hp
      rwa [Nat.mod_eq_of_lt hn] at hp
    simp only [entry, List.length_cons, List.length_append] at hp ⊢
    omega
  obtain ⟨sec, hs⟩ := encSection_ok_of_lt (n := 10) (c := 1) hc
  exact ⟨_, sec, hco, hs⟩

public theorem encode (ms : List Wasm.MemoryType) (b : BitVec 64) (hv : ∀ mt ∈ ms, mt.Valid)
    (hcount : ms.length < 2 ^ 32) (hsize : (memoryBody ms).length < 2 ^ 32) :
    ∃ bs, encodeModule? (core ms b) = .ok bs := by
  have hm : encVec encMemory ms = .ok (memoryBody ms) := by
    rw [encVec, encodeMemories ms hv, encU32, ite_eq_left hcount]
    rfl
  obtain ⟨sm, hsm⟩ := encSection_ok_of_lt (n := 5) (c := ms.length) hsize
  obtain ⟨co, sc, hco, hsc⟩ := codeSection ms b
  have hadm : ((true && !(core ms b).data.isEmpty) ||
      (codesDataIdxs ((core ms b).funcs.map fun f => (f.locals, f.body))).isEmpty) = true := by
    simp [core, MemPlainFunc.core, codesDataIdxs, Expr.dataIdxs, Instr.dataIdxs]
  have hty : encVec encRecType (core ms b).types = .ok [1, 0x60, 0, 1, 0x7e] := by
    change encVec encRecType (core [] 0).types = _
    cbv
  have hfn : encVec (fun f : Wasm.Func => pure (encIdx f.type)) (core ms b).funcs = .ok [1, 0] := by
    change encVec (fun f : Wasm.Func => pure (encIdx f.type)) (core [] 0).funcs = _
    cbv
  have hm' : encVec encMemory (core ms b).memories = .ok (memoryBody ms) := hm
  have empty {α : Type} (f : α → Except String (List UInt8)) : encVec f [] = .ok [0] := by
    rw [encVec, List.length_nil, show encU32 0 = .ok [0] by cbv]
    rfl
  unfold encodeModule? encodeModuleWith?
  rw [ite_eq_left hadm, hty, hfn, hm', hco]
  have skip (id : UInt8) (xs : List UInt8) : encSection id 0 xs = .ok [] := rfl
  have okBind {α β : Type} (v : α) (f : α → Except String β) : (Except.ok v >>= f) = f v := rfl
  simp only [core, MemPlainFunc.core, empty, List.length_nil, List.length_singleton,
    show encU32 0 = .ok [0] by cbv, okBind, hsm, hsc, skip,
    List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show encSection 1 1 [1, 0x60, 0, 1, 0x7e] = .ok [1, 5, 1, 0x60, 0, 1, 0x7e] by cbv,
    show encSection 3 1 [1, 0] = .ok [3, 2, 1, 0] by cbv]
  exact ⟨_, rfl⟩

public theorem decode_of_encoded (ms : List Wasm.MemoryType) (b : BitVec 64) {bs : List UInt8}
    (he : encodeModule? (core ms b) = .ok bs) : decode? ⟨bs.toArray⟩ = some (core ms b) := by
  apply decode?_encodeModule? he
  intro f hf
  simp only [core, MemPlainFunc.core, List.mem_singleton] at hf
  subst f
  exact Nat.zero_le _

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainI64
