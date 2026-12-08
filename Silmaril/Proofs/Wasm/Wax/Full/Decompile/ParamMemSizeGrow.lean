module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Encodes.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Total.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Binaryen.Exe.EncodeInstrsAppendThms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms

@[expose] public section

/-! # A chain of memory.size and memory.grow

The sequence checker and fold oracle use the same indexed memory signatures. In the
forward direction the induction tracks the result cell of each call and the instructions
emitted by the registered lanes. The two index spaces have the same declaration order. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow
open Silmaril Silmaril.Wasm.Validation

/-! ## Validation, recovery and conversion -/

section

private theorem sizeStep (C : Context) (x : Wasm.MemIdx) (a : Wasm.AddrType)
    (h : C.mems[x.toNat]?.map (·.address) = some a) :
    checkInstr atomC tyOkC C [] (.memorySize x) = some (.normal 0 [] [a.valType]) := by
  have sig : memorySig? C (.memorySize x) = some (.plain [] [a.valType]) := by
    cases hm : C.mems[x.toNat]? <;> simp [hm] at h
    simp [memorySig?, hm, h]
  have hc : memoryCheck? C [] (.memorySize x) = some (0, [], [a.valType]) := by
    rw [memoryCheck?, sig]; cases a <;> with_unfolding_all rfl
  simp only [checkInstr, directStep, atomC, atomicB?, hc]
  with_unfolding_all rfl

private theorem growStep (C : Context) (x : Wasm.MemIdx) (a : Wasm.AddrType)
    (h : C.mems[x.toNat]?.map (·.address) = some a) :
    checkInstr atomC tyOkC C [a.valType] (.memoryGrow x) = some (.normal 1 [] [a.valType]) := by
  have sig : memorySig? C (.memoryGrow x) = some (.plain [a.valType] [a.valType]) := by
    cases hm : C.mems[x.toNat]? <;> simp [hm] at h
    simp [memorySig?, hm, h]
  have hc : memoryCheck? C [a.valType] (.memoryGrow x) = some (1, [], [a.valType]) := by
    rw [memoryCheck?, sig]; cases a <;> with_unfolding_all rfl
  simp only [checkInstr, directStep, atomC, atomicB?, hc]
  with_unfolding_all rfl

private theorem checkCode (C : Context) (a : Wasm.AddrType) (e : Chain)
    (ht : e.Typed C.mems a) (rest : Wasm.Expr) :
    checkSeq atomC tyOkC C [] false (some [a.valType]) (e.code ++ rest) =
      checkSeq atomC tyOkC C [a.valType] false (some [a.valType]) rest := by
  have ok : (localsOk C [] && resOk tyOkC C.toTypeCtx [a.valType]) = true := by
    cases a <;> with_unfolding_all rfl
  induction e generalizing rest with
  | size x =>
    simp only [Chain.code, List.singleton_append, checkSeq, padFor, Bool.false_eq_true,
      ↓reduceIte, show padStack 0 [] = [] from rfl, sizeStep C x a ht, ok]
    change (match checkSeq atomC tyOkC C [a.valType] false (some [a.valType]) rest with
      | some (out, xs, k) => some (out, xs, k + 0)
      | none => none) = _
    split <;> simp_all
  | grow x d ih =>
    rw [Chain.code, List.append_assoc, ih ht.2]
    simp only [List.singleton_append, checkSeq, padFor, Bool.false_eq_true,
      ↓reduceIte, show padStack 0 [a.valType] = [a.valType] from rfl, growStep C x a ht.1, ok]
    change (match checkSeq atomC tyOkC C [a.valType] false (some [a.valType]) rest with
      | some (out, xs, k) => some (out, xs, k + 0)
      | none => none) = _
    split <;> simp_all

private def termOf : Chain → Fold.Term
  | .size x => .node (.memorySize x) 0 [] []
  | .grow x d => .node (.memoryGrow x) 0 [termOf d] []

private theorem foldCode (C : Context) (a : Wasm.AddrType) (e : Chain)
    (ht : e.Typed C.mems a) (rest : Wasm.Expr) :
    Fold.foldSeq Stack.oracle ⟨C, [], false⟩ [] (e.code ++ rest) =
      Fold.foldSeq Stack.oracle ⟨C, [a.valType], false⟩ [(termOf e, 1)] rest := by
  induction e generalizing rest with
  | size x =>
    simp only [Chain.code, List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step,
      padFor, Bool.false_eq_true, ↓reduceIte, show padStack 0 [] = [] from rfl, sizeStep C x a ht]
    rfl
  | grow x d ih =>
    rw [Chain.code, List.append_assoc, ih ht.2]
    simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, show padStack 0 [a.valType] = [a.valType] from rfl,
      growStep C x a ht.1]
    rfl

private theorem termWax (tys : List Wasm.SubType) (n : Nat) (e : Chain) :
    Convert.term tys n (termOf e) = .ok ([], e.wax, []) := by
  induction e with
  | size x => exact Convert.term_memorySize tys n x
  | grow x d ih =>
    have hp : Convert.hasParams d.wax = false := by cases d <;> rfl
    rw [termOf, Convert.term_memoryGrow tys n x _ _ _ _ ih, hp]
    rfl

variable (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)

private def ctx : Context :=
  ((Stack.moduleContext? (core ms a e)).getD {}).funcBody [] [a.valType] []

private theorem ctx_mems : (ctx ms a e).mems = ms := by
  cases a <;> with_unfolding_all rfl

theorem validate (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) :
    validate? (core ms a e) = some ⟨[], []⟩ := by
  have hm : ms.all memCheck = true := by
    simpa [List.all_eq_true, memCheck, memTypeCheck] using hv
  have he : exprC (ctx ms a e) e.code [a.valType] = true := by
    have hs := checkCode (ctx ms a e) a e (by rwa [ctx_mems]) []
    rw [List.append_nil] at hs
    unfold exprC checkExpr?
    rw [hs]
    cases a <;> with_unfolding_all rfl
  have gate : (if (exprC (ctx ms a e) e.code [a.valType] && true) then
      some (⟨[], []⟩ : CModuleType) else none) = some ⟨[], []⟩ := by rw [he]; rfl
  simp [validate?, checkModule?, core, defaultCheckers, hm, allPairs]
  cases a <;> with_unfolding_all exact gate

private theorem foldModule (ht : e.Typed ms a) :
    Stack.foldModule? (core ms a e) = some [[termOf e]] := by
  have hs := foldCode (ctx ms a e) a e (by rwa [ctx_mems]) []
  rw [List.append_nil] at hs
  have hf : Stack.foldModule? (core ms a e) =
      some [Fold.fold Stack.oracle ⟨ctx ms a e, [], false⟩ e.code] := by
    cases a <;> with_unfolding_all rfl
  rw [hf, Fold.fold, hs]; rfl

theorem decompile (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) :
    Convert.decompile (core ms a e) = .ok (ast ms a e) := by
  have ho : ∃ v, Input.ofModule (core ms a e) = .ok v := by
    unfold Input.ofModule
    split
    · exact ⟨_, rfl⟩
    · rename_i h; rw [validate ms a e hv ht] at h; cases h
  obtain ⟨v, hi⟩ := ho
  have hx : Convert.loweredExports (core ms a e) 0 0 = [] := by
    simp [Convert.loweredExports, core]
  have hf : Convert.forest (core ms a e).typeDefinitions 1 [termOf e] = .ok ([e.wax], []) := by
    rw [Convert.forest, Convert.terms, termWax, Convert.terms]; rfl
  have hfun : Convert.funcField (core ms a e) 0 ⟨⟨⟨0, by decide⟩⟩, [], e.code⟩ [termOf e] =
      .ok (fnDecl a e) := by
    unfold Convert.funcField
    rw [hf]; cases a <;> with_unfolding_all rfl
  have hty : (core ms a e).types.zipIdx.mapM (fun (r, i) => Convert.typeField i r) =
      .ok [typeDecl a] := by cases a <;> with_unfolding_all rfl
  unfold Convert.decompile
  simp only [hi, foldModule ms a e ht, show (core ms a e).importedFunctions = [] from rfl,
    show (core ms a e).imports = [] from rfl, List.length_nil, List.filter_nil, hx, hty]
  simp [core, ast, bind, Except.bind, pure, Except.pure] at hfun ⊢
  rw [hfun]; simp [Convert.memField, Convert.exportAttrs]

end

/-! ## Rendering -/

section

open Convert

private theorem expr (e : Chain) (p : Nat) (hp : p ≤ Render.pPostfix) :
    Render.expr 1 p e.wax = .ok e.text := by
  induction e generalizing p with
  | size x =>
    simp [Chain.wax, Chain.text, mk, method, ident, L, Located.noLoc, Instr.noLoc,
      Instr.ofDesc, Render.expr, Render.exprs, Render.desc, Render.isIntLit, Render.paren,
      Nat.not_lt.mpr hp, bind, Except.bind, pure, Except.pure]
    apply String.ext; simp [show ∀ z : String, toString z = z from fun _ => rfl]
  | grow x d ih =>
    have hd := ih Render.pAssign (by decide)
    simp [Chain.wax, Chain.text, mk, method, ident, L, Located.noLoc, Instr.noLoc,
      Instr.ofDesc, Render.expr, Render.exprs, Render.desc, Render.isIntLit, Render.paren, hd,
      Nat.not_lt.mpr hp, bind, Except.bind, pure, Except.pure]
    apply String.ext; simp [show ∀ z : String, toString z = z from fun _ => rfl]

private theorem stmts (e : Chain) :
    Render.stmts 1 [e.wax] = .ok ("    " ++ e.text ++ ";\n") := by
  have h : Render.startsWithBlock e.wax = false := by cases e <;> rfl
  simp [Render.stmts, expr e Render.pStmt (by decide), h, bind, Except.bind, pure, Except.pure]
  apply String.ext; simp [Render.indent]

private theorem ty (a : Wasm.AddrType) :
    Render.field (typeDecl a).desc =
      .ok ("type t_0 = fn() -> " ++ MemPlain.atName (MemPlain.waxAddr a) ++ ";\n") := by
  cases a <;> simp [typeDecl, typeName_zero, signature, Render.field, L, Located.noLoc, ident,
    Render.subType, Render.funcType, Render.valType, numType, Render.resultType,
    Wasm.AddrType.intType, bind, Except.bind, pure, Except.pure]
  all_goals apply String.ext; simp [MemPlain.atName, MemPlain.waxAddr, toString]

private theorem fn (a : Wasm.AddrType) (e : Chain) :
    Render.field (fnDecl a e).desc =
      .ok ("fn f_0: t_0() -> " ++ MemPlain.atName (MemPlain.waxAddr a) ++ " {\n    " ++ e.text ++ ";\n}\n") := by
  have hne : "    " ++ e.text ++ ";\n" ≠ "" := by rw [ne_eq, ← String.toList_inj]; simp
  cases a <;>
    simp [fnDecl, signature, Render.field, L, Located.noLoc, ident, typeName_zero, funcName_zero,
      Render.attributes, Render.funcType, Render.valType, Render.braced, stmts, numType, Render.resultType,
      Wasm.AddrType.intType, bind, Except.bind, pure, Except.pure, String.isEmpty_iff, hne]
  all_goals
    apply String.ext
    simp [MemPlain.atName, MemPlain.waxAddr, Render.indent, toString]

private theorem mems (xs : List (Wasm.MemoryType × Nat)) :
    (xs.map fun (mt, i) => memField {} i mt).mapM (fun f => Render.field f.desc) =
      .ok (xs.map fun (mt, i) => MemPlain.memText (memName i) (MemPlain.waxAddr mt.address)
        (UInt64.ofNat mt.limits.min.val) (mt.limits.max.map fun h => UInt64.ofNat h.val)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨mt, i⟩ := x
    have hm : memField {} i mt = MemPlain.memTarget (memName i) (MemPlain.waxAddr mt.address)
        (UInt64.ofNat mt.limits.min.val) (mt.limits.max.map fun h => UInt64.ofNat h.val) := by
      cases mt; rename_i a l; cases a <;> rfl
    simp only [List.map_cons, List.mapM_cons, hm, MemPlain.render_mem, ih]; rfl

theorem render (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) :
    Render.render (ast ms a e) = .ok (source ms a e) := by
  simp only [Render.render, ast, source, List.mapM_append, List.mapM_cons, List.mapM_nil,
    ty, fn, mems]
  rfl

end

/-! ## Resolving the generated names and projecting the module -/

section

private theorem memName_inj {i j : Nat} (h : Convert.memName i = Convert.memName j) : i = j := by
  apply localName_injective
  have h' := congrArg String.toList h
  simp only [Convert.memName, String.toList_append] at h'
  unfold Convert.localName
  rw [String.toList_inj.mp (List.append_cancel_left h')]

private theorem lookup (ms : List Wasm.MemoryType) (x : Wasm.MemIdx)
    (a : Wasm.AddrType) (h : ms[x.toNat]?.map (·.address) = some a) :
    (space ms).resolve "memory" (.id (Convert.memName x.toNat)) = .ok x.toNat := by
  have lt : x.toNat < ms.length := by
    by_contra hn
    simp [show ms[x.toNat]? = none from List.getElem?_eq_none (by omega)] at h
  have hz : (space ms).toList.zipIdx =
      (List.range ms.length).map (fun i => (some (Convert.memName i), i)) := by
    apply List.ext_getElem <;> simp [space, bindings]
  have hp : ((fun z => z.1 == some (Convert.memName x.toNat)) ∘
        fun i => (some (Convert.memName i), i)) = fun i => decide (i = x.toNat) := by
    funext i
    by_cases hi : i = x.toNat
    · subst i; simp
    · have : Convert.memName i ≠ Convert.memName x.toNat := fun e => hi (memName_inj e)
      simp [hi, this]
  unfold Resolve.Space.resolve
  dsimp only
  rw [hz, List.filter_map, hp, List.filter_eq,
    List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr lt)]
  rfl

private theorem resolveAppend (env : Resolve.Env) (ls : Resolve.Labels) (xs ys : List Target.TInstr) :
    Resolve.instrs env ls (xs ++ ys) = (do
      let a ← Resolve.instrs env ls xs
      let b ← Resolve.instrs env ls ys
      pure (a ++ b)) := by
  induction xs with
  | nil => simp [Resolve.instrs]
  | cons x xs ih => simp only [List.cons_append, Resolve.instrs, ih, bind_assoc, pure_bind]

theorem resolve (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)
    (ht : e.Typed ms a) (env : Resolve.Env) (hs : env.memories = space ms) (ls : Resolve.Labels) :
    Resolve.instrs env ls (symbolic e) = pure (resolved e) := by
  induction e with
  | size x =>
    simp only [symbolic, Resolve.instrs, Resolve.instr, Resolve.plain, Resolve.plain.mem,
      hs, lookup ms x a ht]
    rfl
  | grow x d ih =>
    rw [symbolic, resolveAppend, ih ht.2]
    simp only [Resolve.instrs, Resolve.instr, Resolve.plain, Resolve.plain.mem, hs,
      lookup ms x a ht.1]
    rfl

private theorem toCoreAppend (xs ys : List Target.BInstr) :
    Bridge.toCoreInstrs (xs ++ ys) = (do
      let a ← Bridge.toCoreInstrs xs
      let b ← Bridge.toCoreInstrs ys
      pure (a ++ b)) := by
  induction xs with
  | nil => simp only [List.nil_append, Bridge.toCoreInstrs]; cases Bridge.toCoreInstrs ys <;> rfl
  | cons x xs ih =>
    simp only [List.cons_append, Bridge.toCoreInstrs, ih]
    cases Bridge.toCoreInstr x <;> cases Bridge.toCoreInstrs xs <;> cases Bridge.toCoreInstrs ys <;> rfl

private theorem bridge (e : Chain) : Bridge.toCoreInstrs (resolved e) = .ok e.code := by
  have idx (x : Wasm.MemIdx) : Bridge.toCoreIdx "memory index" x.toNat = .ok x := by
    simp [Bridge.toCoreIdx, Wasm.Idx.toNat, x.value.isLt]
  induction e with
  | size x => simp only [resolved, Bridge.toCoreInstrs, Bridge.toCoreInstr, idx]; rfl
  | grow x d ih =>
    rw [resolved, toCoreAppend, ih]
    simp only [Bridge.toCoreInstrs, Bridge.toCoreInstr, idx]; rfl

private theorem memProjection (ms : List Wasm.MemoryType) :
    Bridge.mapRes Bridge.toCoreMem (ms.map Bridge.toTargetMem) = .ok ms := by
  induction ms with
  | nil => rfl
  | cons t ts ih =>
    have h : Bridge.toCoreMem (Bridge.toTargetMem t) = .ok t := by
      unfold Bridge.toCoreMem Bridge.toTargetMem
      rw [Bridge.toCoreLimits_eq_ok.mpr rfl]; rfl
    rw [List.map_cons, Bridge.mapRes, h, ih]; rfl

theorem project (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) :
    Bridge.toCoreModule (payload ms a (resolved e)) =
      .ok (core ms a e, Bridge.Layout.plain (core ms a e)) := by
  simp only [Bridge.toCoreModule, payload, Bridge.toCoreFuncs, bridge, memProjection]
  cases a <;> with_unfolding_all rfl

end

/-! ## Lowering and elaborating the generated expression -/

section

/-- The receiver name, its read, method name, field access and application may
each carry a different source span. -/
private structure Site where
  name : Loc := Loc.dummy
  recv : Loc := Loc.dummy
  meth : Loc := Loc.dummy
  get : Loc := Loc.dummy
  app : Loc := Loc.dummy

private def receiver (l : Site) (x : Wasm.MemIdx) : Instr Loc :=
  .mk (.get ⟨Convert.memName x.toNat, l.name⟩) l.recv {}

private def fieldGet (l : Site) (x : Wasm.MemIdx) (m : String) : Instr Loc :=
  .mk (.structGet (receiver l x) ⟨m, l.meth⟩) l.get {}

private def app (l : Site) (x : Wasm.MemIdx) (m : String) (args : List (Instr Loc)) : Instr Loc :=
  .mk (.call (fieldGet l x m) args) l.app {}

private def call (l : Site) (x : Wasm.MemIdx) (m : String) (args : List TypedInstr) (ann : Annot) : TypedInstr :=
  let f := Elab.Memory.callee .memory (fieldGet l x m) ⟨Convert.memName x.toNat, l.name⟩ ⟨m, l.meth⟩
  .mk (.call f args) ann {}

private inductive Shaped : Chain → Instr Loc → Prop
  | size (l) (x) : Shaped (.size x) (app l x "size" [])
  | grow (l) (x) {d i} : Shaped d i → Shaped (.grow x d) (app l x "grow" [i])

private theorem shapedWax (e : Chain) : Shaped e e.wax := by
  induction e with
  | size x => exact .size {} x
  | grow x d ih => exact .grow {} x ih

private theorem emptyHints {h : Hints} (hh : relocHints Loc.dummy h = {}) : h = {} := by
  cases h; simpa [relocHints, Option.map_eq_none_iff] using hh

private theorem siteOf {x : Wasm.MemIdx} {meth : String} {args : List (Instr Loc)}
    {z : Instr Loc} (h : relocInstr Loc.dummy z = app {} x meth args) :
    ∃ l ys, z = app l x meth ys ∧ relocInstrs Loc.dummy ys = args := by
  obtain ⟨desc, loc, hints⟩ := z
  cases desc <;> simp [relocInstr, relocDesc, app] at h
  rename_i callee ys
  obtain ⟨⟨hcal, hargs⟩, hh⟩ := h
  obtain ⟨desc, gloc, gh⟩ := callee
  cases desc <;> simp [relocInstr, relocDesc, fieldGet] at hcal
  rename_i recv m
  obtain ⟨⟨hr, hm⟩, hgh⟩ := hcal
  obtain ⟨desc, rloc, rh⟩ := recv
  cases desc <;> simp [relocInstr, relocDesc, receiver] at hr
  rename_i name
  obtain ⟨hn, hrh⟩ := hr
  obtain ⟨_, ml⟩ := m
  obtain ⟨_, nl⟩ := name
  simp [relocIdent] at hm hn
  refine ⟨⟨nl, rloc, ml, gloc, loc⟩, ys, ?_, hargs⟩
  rw [hm, hn, emptyHints hh, emptyHints hgh,
    emptyHints hrh]
  rfl

private theorem shaped {e : Chain} {i : Instr Loc} (h : relocInstr Loc.dummy i = e.wax) :
    Shaped e i := by
  induction e generalizing i with
  | size x =>
    obtain ⟨l, ys, rfl, hs⟩ := siteOf (x := x) (meth := "size") (args := []) h
    cases ys <;> simp [relocInstrs] at hs
    exact .size l x
  | grow x d ih =>
    obtain ⟨l, ys, rfl, hs⟩ := siteOf (x := x) (meth := "grow") (args := [d.wax]) h
    rcases ys with _ | ⟨i, _ | ⟨_, _⟩⟩ <;> simp [relocInstrs] at hs
    exact .grow l x (ih hs)


section
open Lower

private theorem lowerSize (l : Site) (L : GC.LEnv) (x : Wasm.MemIdx) (ann : Annot) :
    lowerWith (lanesWith L) (call l x "size" [] ann) = pure (symbolic (.size x)) := by
  rw [Total.lowerWith_lanesWith_unfold]
  funext t s
  with_unfolding_all rfl

private theorem lowerGrow (l : Site) (L : GC.LEnv) (x : Wasm.MemIdx) (ann : Annot)
    (d : Chain) (i : TypedInstr) (ih : lowerWith (lanesWith L) i = pure (symbolic d)) :
    lowerWith (lanesWith L) (call l x "grow" [i] ann) = pure (symbolic (.grow x d)) := by
  rw [Total.lowerWith_lanesWith_unfold]
  funext t s
  have hg (r : TypedInstr → LowerM (List Target.TInstr)) (arg : TypedInstr) (c : Annot)
      (code : List Target.TInstr) (hr : r arg = pure code) :
      lowerDescWith (lanesWith L) r (call l x "grow" [arg] c) t s =
        .ok (code ++ [.memoryGrow (.id (Convert.memName x.toNat))], s) := by
    have hrec : Memory.lowerAll r [arg] = pure code := by
      simp [Memory.lowerAll, hr]
    have hl : Memory.lane.run (lowerHooksOf r) (call l x "grow" [arg] c) =
        pure (some (code ++ [.memoryGrow (.id (Convert.memName x.toNat))])) := by
      simp only [Memory.lane, Memory.lower?, Memory.lower?.lowerForm, call, Elab.Memory.callee,
        Instr.desc, Elab.Memory.static?, Elab.Memory.static, Memory.lowerMemoryCall, lowerHooksOf, hrec]
      with_unfolding_all rfl
    simp only [lowerDescWith, lanesWith, List.forIn_cons, hl]
    with_unfolding_all rfl
  have res := hg _ _ ann _ ih
  change (lowerDescWith _ _ _ t s >>= _) = _
  rw [res]; rfl

end

open Elab
open Elab.Memory

private theorem offer (l : Site) (fr : List (String × String × Bool)) (cd : Bool)
    (x : Wasm.MemIdx) (m : String) (args : List (Instr Loc)) (hm : m = "size" ∨ m = "grow")
    (r : Instr Loc → ElabM TypedInstr) (c : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (s s' : State) (out : TypedInstr)
    (h : Memory.lane.run (hooksOf (configWith fr cd) r c) (app l x m args) env s = .ok (some out, s')) :
    elabDescWith (configWith fr cd) r c (app l x m args) env s = .ok (out, s') := by
  let hooks := hooksOf (configWith fr cd) r c
  have h1 : Control.lane.run hooks (app l x m args) env s = .ok (none, s) := by with_unfolding_all rfl
  have h2 : Methods.lane.run hooks (app l x m args) env s = .ok (none, s) := by
    rcases hm with rfl | rfl <;> with_unfolding_all rfl
  have lanes : (configWith fr cd).lanes =
      [Control.lane, Methods.lane, Memory.lane] ++ (configWith fr cd).lanes.drop 3 := rfl
  unfold elabDescWith
  rw [lanes]
  simp only [hooks] at h1 h2
  simp only [show (app l x m args).desc = .call (fieldGet l x m) args from rfl,
    List.cons_append, List.nil_append, List.forIn_cons, bind, ReaderT.bind, StateT.bind,
    Except.bind, h1, h2, h, pure, ReaderT.pure, StateT.pure, Except.pure]

private theorem memoryOffer (l : Site) (hooks : Hooks) (x : Wasm.MemIdx)
    (m : String) (args : List (Instr Loc)) (hm : m = "size" ∨ m = "grow")
    (env : ModuleEnv) (s s' : State) (out : TypedInstr) (a : AddrType)
    (hl : s.locals = []) (ha : (Memory.Env.ofModule env).memories.lookup (Convert.memName x.toNat) = some a)
    (hr : elabMemMgmt {Memory.Env.ofModule env with refs := hooks.refs} hooks.elabInstr
      (app l x m args) (fieldGet l x m) (⟨Convert.memName x.toNat, l.name⟩ : Ident) (⟨m, l.meth⟩ : Ident)
      a args env s = .ok (out, s')) :
    Memory.lane.run hooks (app l x m args) env s = .ok (some out, s') := by
  have hx : memory? {Memory.Env.ofModule env with refs := hooks.refs}
      (⟨Convert.memName x.toNat, l.name⟩ : Ident) env s = .ok (some a, s) := by
    have h : shadowed (⟨Convert.memName x.toNat, l.name⟩ : Ident) env s = .ok (false, s) := by
      change Except.ok ((s.locals.lookup _).isSome, s) = _; rw [hl]; rfl
    simp only [memory?, bind, ReaderT.bind, StateT.bind, Except.bind, h]
    change Except.ok (((Memory.Env.ofModule env).memories.lookup (Convert.memName x.toNat)), s) = _
    rw [ha]
  have ht : Family.ofMethodName? m = none ∧ Scalar.ofName? m = none ∧
      SimdKind.ofName? m = none ∧ isMgmt m = true := by
    rcases hm with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  let recv := receiver l x
  simp only [Memory.lane, Memory.elab?,
    show (app l x m args).desc = .call (fieldGet l x m) args from rfl,
    show (fieldGet l x m).desc = .structGet recv (⟨m, l.meth⟩ : Ident) from rfl,
    show receiver? recv = some (⟨Convert.memName x.toNat, l.name⟩ : Ident) from rfl,
    ht.1, ht.2.1, ht.2.2.1, ht.2.2.2,
    ↓reduceIte, bind, ReaderT.bind, StateT.bind, Except.bind,
    show (read : ElabM ModuleEnv) env s = .ok (env, s) from rfl,
    pure, ReaderT.pure, StateT.pure, Except.pure, hx, hr]

/-- A call changes only the store and preserves every existing value-typed cell.
In particular, this preserves the return cell allocated before the body. -/
private def Done (env : ModuleEnv) (s : State) (a : AddrType) (e : Chain)
    (E : ElabM TypedInstr) : Prop :=
  ∃ i t k, E env s = .ok (i, t) ∧ i.info.cells = #[k] ∧
    t.store.get k = .valtype (addrType a) ∧
    t = {s with store := t.store} ∧
    (∀ j T, s.store.get j = .valtype T → t.store.get j = .valtype T) ∧
    ∀ L, Lower.lowerWith (Lower.lanesWith L) i = pure (symbolic e)

private theorem checkValue (env : ModuleEnv) (s : State) (a : AddrType) (i : TypedInstr)
    (k : Cell) (hc : i.info.cells = #[k]) (hv : s.store.get k = .valtype (addrType a)) :
    checkAt i (addrType a) env s = .ok ((), s) := by
  have ho : one i env s = .ok (k, s) := by simp only [one, hc]; rfl
  have hg : getT k env s = .ok (.valtype (addrType a), s) := by
    change Except.ok (s.store.get k, s) = _; rw [hv]
  simp only [checkAt, bind, ReaderT.bind, StateT.bind, Except.bind, ho, check, hg]
  cases a <;> with_unfolding_all rfl

variable (fr : List (String × String × Bool)) (cd : Bool)
variable (r : Instr Loc → ElabM TypedInstr) (c : IValType → Instr Loc → ElabM TypedInstr)
variable (env : ModuleEnv) (s : State) (a : AddrType) (x : Wasm.MemIdx)

private theorem elabSize (l : Site) (hl : s.locals = [])
    (ha : (Memory.Env.ofModule env).memories.lookup (Convert.memName x.toNat) = some a) :
    Done env s a (.size x) (elabDescWith (configWith fr cd) r c (app l x "size" [])) := by
  let v := s.store.make (.valtype (addrType a))
  refine ⟨call l x "size" [] ⟨#[v.1], l.app⟩, {s with store := v.2}, v.1,
    ?_, rfl, get_make_new _ _, rfl, get_make_old _ _, fun L => lowerSize l L x _⟩
  apply offer l fr cd x "size" [] (.inl rfl)
  apply memoryOffer l _ _ _ _ (.inl rfl) _ _ _ _ _ hl ha
  with_unfolding_all rfl

private theorem elabGrow (l : Site) (d : Chain) (arg : Instr Loc) (hl : s.locals = [])
    (ha : (Memory.Env.ofModule env).memories.lookup (Convert.memName x.toNat) = some a)
    (hd : Done env s a d (r arg)) :
    Done env s a (.grow x d) (elabDescWith (configWith fr cd) r c (app l x "grow" [arg])) := by
  obtain ⟨i, t, k, hi, hc, hv, ht, old, low⟩ := hd
  let v := t.store.make (.valtype (addrType a))
  refine ⟨call l x "grow" [i] ⟨#[v.1], l.app⟩, {t with store := v.2}, v.1,
    ?_, rfl, get_make_new _ _, by rw [ht],
    fun j T h => get_make_old _ _ _ _ (old j T h), fun L => lowerGrow l L x _ d i (low L)⟩
  apply offer l fr cd x "grow" [arg] (.inr rfl)
  apply memoryOffer l _ _ _ _ (.inr rfl) _ _ _ _ _ hl ha
  simp only [elabMemMgmt,
    show (hooksOf (configWith fr cd) r c).elabInstr = r from rfl,
    bind, ReaderT.bind, StateT.bind, Except.bind, hi, checkValue env t a i k hc hv]
  with_unfolding_all rfl

private theorem bindAt (ms : List Wasm.MemoryType) (k i : Nat) :
    ((ms.zipIdx k).map fun (mt, n) => (Convert.memName n, MemPlain.waxAddr mt.address)).lookup
      (Convert.memName (k + i)) = ms[i]?.map (fun mt => MemPlain.waxAddr mt.address) := by
  induction ms generalizing k i with
  | nil => simp
  | cons t ts ih =>
    cases i with
    | zero => simp
    | succ i =>
      have ne : Convert.memName (k + (i + 1)) ≠ Convert.memName k := by
        intro h; have := memName_inj h; omega
      simp only [List.zipIdx_cons, List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
      rw [show k + (i + 1) = (k + 1) + i by omega, ih]; rfl

private theorem depth {e : Chain} {i : Instr Loc} (sh : Shaped e i) : e.code.length ≤ nestDepth i := by
  induction sh with
  | size l x => simp [Chain.code, app, nestDepth, descDepth, listDepth]
  | grow l x _ ih =>
    simp only [Chain.code, app, nestDepth, descDepth, listDepth, List.length_append, List.length_singleton]
    omega

private theorem elaborate (ms : List Wasm.MemoryType) (w : Wasm.AddrType)
    (e : Chain) (i : Instr Loc) (sh : Shaped e i) (ht : e.Typed ms w) (hl : s.locals = [])
    (hb : (Memory.Env.ofModule env).memories = bindings ms) :
    Done env s (MemPlain.waxAddr w) e (elabWith (configWith fr cd) i) := by
  have hit (j : Wasm.MemIdx) (h : ms[j.toNat]?.map (·.address) = some w) :
      (Memory.Env.ofModule env).memories.lookup (Convert.memName j.toNat) = some (MemPlain.waxAddr w) := by
    rw [hb, bindings, show j.toNat = 0 + j.toNat by omega, bindAt]
    simpa [Function.comp_def] using congrArg (Option.map MemPlain.waxAddr) h
  let cfg := configWith fr cd
  have fuel (d : Chain) (arg : Instr Loc) (hd : Shaped d arg) (h : d.Typed ms w)
      (n : Nat) (hn : d.code.length ≤ n) :
      Done env s (MemPlain.waxAddr w) d (elabFuel cfg n arg) := by
    induction hd generalizing n with
    | size l j =>
      cases n with
      | zero => simp [Chain.code] at hn
      | succ n => exact elabSize fr cd _ _ env s _ j l hl (hit j h)
    | grow l j _ ih =>
      cases n with
      | zero => simp [Chain.code] at hn
      | succ n =>
        exact elabGrow fr cd _ _ env s _ j l _ _ hl (hit j h.1)
          (ih h.2 n (by simpa [Chain.code] using hn))
  have atBudget (n : Nat) (d : Chain) (arg : Instr Loc) (hd : Shaped d arg) (h : d.Typed ms w) :
      Done env s (MemPlain.waxAddr w) d (elabAt cfg n arg) := by
    induction n generalizing d arg with
    | zero => exact fuel d arg hd h (elabBudget arg) (by have := depth hd; unfold elabBudget; omega)
    | succ n ih =>
      cases hd with
      | size l j => exact elabSize fr cd _ _ env s _ j l hl (hit j h)
      | grow l j h' => exact elabGrow fr cd _ _ env s _ j l _ _ hl (hit j h.1) (ih _ _ h' h.2)
  exact atBudget _ e i sh ht

private theorem holes {e : Chain} {i : Instr Loc} (sh : Shaped e i) :
    (holeEvents i).filter (·.1) = [] := by
  have hr (l : Site) (x : Wasm.MemIdx) : holeEvents (receiver l x) = [(false, l.recv)] := by
    rw [holeEvents_eq]; simp [receiver, Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
  have hg (l : Site) (x : Wasm.MemIdx) (m : String) :
      holeEvents (fieldGet l x m) = [(false, l.recv), (false, l.get)] := by
    rw [holeEvents_eq]; simp [fieldGet, Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, hr]
  induction sh <;> rw [holeEvents_eq] <;>
    simp_all [app, Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.filter_append]

private theorem returns (hooks : Hooks) (loc : Loc) (v r : Cell) (w : AddrType) (env : ModuleEnv) (s : State)
    (hr : s.store.get r = .valtype (addrType w)) (hv : s.store.get v = .valtype (addrType w)) :
    checkValues hooks loc #[v] #[r] env s = .ok ((), s) := by
  cases w <;> simp [checkValues, checkWith, check, getT, hr, hv, forIn, ForIn.forIn, addrType,
    bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, ValType.same, Elab.i32, Elab.i64]

private theorem body (cfg : Config) (w : Wasm.AddrType) (e : Chain) (i : Instr Loc)
    (sh : Shaped e i) (loc : Loc) (r : Cell)
    (run : ∀ v : State, v.locals = s.locals →
      Done env v (MemPlain.waxAddr w) e (elabWith cfg i))
    (hr : s.store.get r = .valtype (addrType (MemPlain.waxAddr w))) :
    ∃ y t, elabFuncWithBody cfg (signature w).results [i] loc none #[r] env s = .ok ([y], t) ∧
      ∀ L, Lower.lowerWith (Lower.lanesWith L) y = pure (symbolic e) := by
  let T := addrType (MemPlain.waxAddr w)
  let lab : LabelInfo := ⟨none, some #[r], [], false⟩
  let u := { s with labels := lab :: s.labels }
  let v := { u with reachable := true, holes := [], blockArgs := #[] }
  obtain ⟨y, t, k, he, hc, hv, hstate, old, low⟩ := run v rfl
  let st := t.store
  have hseq := seqWith_single (elabWith cfg) i (some (T, elabCheckedWith cfg)) env u t y k
    (holes sh) (by cases sh <;> rfl) (by cases sh <;> rfl) (by cases sh <;> rfl)
    (by cases sh <;> rfl) he hc (by rw [hstate]) (by rw [hstate])
  let σ := { s with
    store := st, reachable := true, blockArgs := #[], seqUninit := s.uninit,
    uninit := s.uninit ++ s.uninit.filter (· ∉ s.uninit)}
  have hlabel : withLabel none (some #[r]) ((mkHooks cfg).elabSeqAt (some T) [i]) env s =
      .ok ((([y], #[k], true), lab), σ) := by
    rw [hstate] at hseq
    simp only [ReaderT.run, StateT.run, u, v, lab] at hseq
    simp only [withLabel, mkHooks, hooksOf, Option.map_some, bind, ReaderT.bind, StateT.bind,
      Except.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, liftM, monadLift, MonadLift.monadLift,
      MonadLiftT.monadLift, pure, Except.pure, hseq]
    rfl
  have hres : resolveValType loc (Convert.numType (.int w.intType)) env s = .ok (T, s) := by
    cases w <;> with_unfolding_all rfl
  have hret : retagLastBlock [y] #[k] true #[r] = false := by simp [retagLastBlock]
  have hcv := returns (mkHooks cfg) loc k r (MemPlain.waxAddr w) env σ (old r _ hr) hv
  refine ⟨y, σ, ?_, low⟩
  simp only [elabFuncWithBody, signature, bind, ReaderT.bind, StateT.bind, Except.bind, Functor.map,
    StateT.map, hres, Option.map_none, hlabel, pure, Except.pure,
    show (get : ElabM State) env σ = .ok (σ, σ) from rfl, show σ.reachable = true from rfl,
    hret, Bool.false_eq_true, ↓reduceIte, Array.size_singleton, List.length_singleton, beq_self_eq_true, hcv]
  rfl

theorem located_function (ms : List Wasm.MemoryType) (w : Wasm.AddrType) (e : Chain)
    (ht : e.Typed ms w) (i : Instr Loc) (hi : relocInstr Loc.dummy i = e.wax)
    (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (hb : (Memory.Env.ofModule env).memories = bindings ms) (loc : Loc) :
    ∃ y store, Elab.run env (elabFuncWith (configWith fr cd) [] (signature w).results [i] loc) =
      .ok ([y], store) ∧ ∀ L, Lower.lowerWith (Lower.lanesWith L) y = pure (symbolic e) := by
  let v := ({} : Store).make (.valtype (addrType (MemPlain.waxAddr w)))
  let s : State := { store := v.2, returns := #[v.1] }
  obtain ⟨y, t, hy, low⟩ := body env s (configWith fr cd) w e i (shaped hi) loc v.1
    (fun t hl => elaborate fr cd env t ms w e i (shaped hi) ht hl hb) (get_make_new _ _)
  refine ⟨y, t.store, ?_, low⟩
  have go : elabFuncWith (configWith fr cd) [] (signature w).results [i] loc none env {} =
      .ok ([y], { t with locals := [] }) := by
    have eq : elabFuncWith (configWith fr cd) [] (signature w).results [i] loc none env {} =
        (elabFuncWithBody (configWith fr cd) (signature w).results [i] loc none #[v.1] env s >>= fun (b, u) =>
          Except.ok (b, { u with locals := [] })) := by cases w <;> with_unfolding_all rfl
    rw [eq, hy]; rfl
  change Except.map _ (elabFuncWith _ _ _ _ _ _ env {}) = _
  rw [go]; rfl

theorem expression_roundTrip (ms : List Wasm.MemoryType) (w : Wasm.AddrType)
    (e : Chain) (ht : e.Typed ms w) (fr : List (String × String × Bool)) (cd : Bool)
    (env : ModuleEnv) (s : State) (hl : s.locals = [])
    (hb : (Memory.Env.ofModule env).memories = bindings ms)
    (renv : Resolve.Env) (hs : renv.memories = space ms) (ls : Resolve.Labels) :
    ∃ i t k, elabWith (configWith fr cd) e.wax env s = .ok (i, t) ∧
      i.info.cells = #[k] ∧ t.store.get k = .valtype (addrType (MemPlain.waxAddr w)) ∧
      (∀ L, Lower.lowerWith (Lower.lanesWith L) i = pure (symbolic e)) ∧
      Resolve.instrs renv ls (symbolic e) = pure (resolved e) ∧
      Bridge.toCoreInstrs (resolved e) = .ok e.code := by
  obtain ⟨i, t, k, hi, hc, hv, _, _, hlow⟩ :=
    elaborate fr cd env s ms w e e.wax (shapedWax e) ht hl hb
  exact ⟨i, t, k, hi, hc, hv, hlow, resolve ms w e ht renv hs ls, bridge e⟩

end

/-! ## Core encoding and normalization -/

section

open Silmaril.Wasm.Binaryen.Exe Silmaril.Wasm.Binary.Core

private theorem encodeCode (e : Chain) : encInstrs e.code = .ok e.bytes := by
  induction e with
  | size x =>
    simp [Chain.code, Chain.bytes, encInstrs, encInstr, encMemoryIdx, bind, Except.bind, pure, Except.pure]
  | grow x d ih =>
    exact encInstrs_append_ok ih (by
      simp [encInstrs, encInstr, encMemoryIdx, bind, Except.bind, pure, Except.pure])

private theorem noData (e : Chain) : Expr.dataIdxs e.code = [] := by
  induction e <;> simp_all [Expr.dataIdxs, Chain.code, Instr.dataIdxs]

private theorem encMems (ms : List Wasm.MemoryType) (hv : ∀ mt ∈ ms, mt.Valid) :
    encList encMemory ms = .ok (ms.flatMap MemPlain.memBytes) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [encList, MemPlain.encMemory_memBytes m (hv m (by simp)),
      ih (fun t ht => hv t (by simp [ht]))]; rfl

private theorem entryFits (e : Chain) (h : (codeBody e).length < 2 ^ 32) :
    (0 :: (e.bytes ++ [0x0b])).length < 2 ^ 32 := by
  simp only [codeBody, List.length_cons, List.length_append] at h ⊢
  omega

private theorem encode (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)
    (hv : ∀ mt ∈ ms, mt.Valid) (hb : Fits ms e) (hn : ms ≠ []) :
    encodeModule? (core ms a e) = .ok (fileBytes ms a e) := by
  have he := entryFits e hb.code
  have hme : encVec encMemory ms = .ok (memoryBody ms) := by
    rw [encVec, encMems ms hv, encU32, ite_eq_left hb.count]; rfl
  have hco : encVec encCode (core ms a e).funcs = .ok (codeBody e) := by
    have h0 : encLocals [] = .ok [0] := by cbv
    have h1 : encU32 1 = .ok [1] := by cbv
    simp only [core, encVec, List.length_singleton, h1, encList, encCode, Wasm.Func.locals,
      Wasm.Func.body, List.length_nil,
      show 0 < 2 ^ 32 from by decide, ↓reduceIte, h0, encExpr, encodeCode, bind, Except.bind,
      pure, Except.pure, List.singleton_append, List.append_nil, codeBody]
    rw [encU32, ite_eq_left he]
    rfl
  have sec (id : UInt8) (count : Nat) (body : List UInt8)
      (hc : count ≠ 0) (h : body.length < 2 ^ 32) :
      encSection id count body = .ok ([id] ++ encU body.length ++ body) := by
    rw [encSection, ite_eq_right hc, encU32, ite_eq_left h]; rfl
  have hm := sec 5 ms.length _ (by simpa using hn) hb.memories
  have hc := sec 10 1 _ (by decide) hb.code
  have okBind : ∀ {α β : Type} (v : α) (f : α → Except String β),
      (Except.ok v >>= f) = f v := fun _ _ => rfl
  unfold encodeModule? encodeModuleWith?
  simp only [hco]
  simp only [core, codesDataIdxs, List.map_cons, List.map_nil, List.flatMap_cons, Wasm.Func.body, noData,
    List.flatMap_nil, List.nil_append, List.isEmpty_nil, Bool.or_true, ↓reduceIte, hme,
    List.length_singleton, okBind, hm, hc]
  let ty := resultByte a
  have hty : encVec encRecType (core ms a e).types = .ok [1, 0x60, 0, 1, ty] := by
    cases a <;> cbv
  have hfn : encVec (fun f : Wasm.Func => pure (encIdx f.type)) (core ms a e).funcs = .ok [1, 0] := by
    cbv
  have hempty {α : Type} (f : α → Except String (List UInt8)) : encVec f [] = .ok [0] := by
    rw [encVec, List.length_nil, show encU32 0 = .ok [0] by cbv]; rfl
  have hskip (i : UInt8) (xs : List UInt8) : encSection i 0 xs = .ok [] := rfl
  have h1 := sec 1 1 [1, 0x60, 0, 1, ty] (by decide) (by simp)
  have h3 := sec 3 1 [1, 0] (by decide) (by decide)
  simp only [core] at hty hfn
  simp only [hty, hfn, hempty, List.length_nil, hskip, okBind, h1, h3,
    show encU32 0 = .ok [0] by cbv]
  simp [fileBytes, ty, okBind, encSection, pure, Except.pure,
    show encU 5 = [5] by cbv, show encU 2 = [2] by cbv]

/-! ## The plain Wax module writer -/

open Silmaril.Wasm.Wax.Full.Binary.Decode (Emits)

private theorem emitThen {c d : Binary.Enc Unit} {xs ys : List UInt8}
    (hc : Emits c xs) (hd : Emits d ys) : Emits (do c; d) (xs ++ ys) := by
  intro s
  rw [StateT.run_bind, hc s]
  simp only [bind, Except.bind]
  rw [hd]; simp

private theorem emitU32 {n : Nat} (w : String) (h : n < 2 ^ 32) :
    Emits (Binary.u32 n w) (encU n) := by
  intro s
  rw [Binary.u32, Binary.u32?, ite_eq_left h, Bridge.uleb_eq_encU]; rfl

private theorem emitRun {c : Binary.Enc Unit} {xs : List UInt8} (hc : Emits c xs) :
    Binary.run c = .ok { bytes := xs.toArray } := by
  unfold Binary.run; rw [hc]; simp; rfl

private theorem emitSection (id : Nat) {c : Binary.Enc Unit} {xs : List UInt8}
    (hc : Binary.run c = .ok { bytes := xs.toArray }) (h : xs.length < 2 ^ 32) :
    Emits (Binary.sect id c) ([id.toUInt8] ++ encU xs.length ++ xs) := by
  intro s
  have hs : (Binary.sub c).run s = .ok ({ bytes := xs.toArray }, s) := by
    unfold Binary.sub; rw [hc]; rfl
  rw [Binary.sect, StateT.run_bind, hs]
  simp only [bind, Except.bind, List.size_toArray]
  exact emitThen (emitThen (fun _ => rfl) (emitU32 _ h)) (fun _ => rfl) s

private theorem emitMem (mt : Wasm.MemoryType) :
    Emits (Binary.limits (Bridge.toTargetMem mt)) (MemPlain.memBytes mt) := by
  have u (n : Fin (2 ^ 64)) : Emits (Binary.u64 n.val "limit") (encU n.val) := by
    intro s
    rw [Binary.u64, Binary.u64?, ite_eq_left n.isLt, Bridge.uleb_eq_encU]; rfl
  have b (flag : Nat) : Emits (Binary.byte flag) [flag.toUInt8] := fun _ => rfl
  have nil : Emits (pure ()) [] := fun s => by simp; rfl
  obtain ⟨addr, lo, hi⟩ := mt
  cases hi with
  | none =>
    have step (f : Nat) := emitThen (b f) (emitThen (u lo) nil)
    simp only [List.append_nil] at step
    cases addr
    · exact step 0
    · exact step 4
  | some hi =>
    have step (f : Nat) := emitThen (b f) (emitThen (u lo) (emitThen (u hi) nil))
    simp only [List.append_nil, ← List.append_assoc] at step
    cases addr
    · exact step 1
    · exact step 5

private theorem emitMems (ms : List Wasm.MemoryType) (h : ms.length < 2 ^ 32) :
    Emits (Binary.vec Binary.limits (ms.map Bridge.toTargetMem)) (memoryBody ms) := by
  have all (ts : List Wasm.MemoryType) :
      Emits ((ts.map Bridge.toTargetMem).forM Binary.limits) (ts.flatMap MemPlain.memBytes) := by
    induction ts with
    | nil => intro s; simp; rfl
    | cons t ts ih => exact emitThen (emitMem t) ih
  unfold Binary.vec
  rw [List.length_map]
  exact emitThen (emitU32 _ h) (all ms)

private theorem emitsIndex (op : Nat) (x : Wasm.MemIdx) :
    Emits (do Binary.byte op; Binary.u32 x.toNat "memory index")
      (op.toUInt8 :: encIdx x) := by
  exact emitThen (xs := [op.toUInt8]) (fun _ => rfl) (emitU32 _ x.value.isLt)

private theorem emitsCode (e : Chain) : Emits (Binary.instrs (resolved e)) e.bytes := by
  have single (i : Target.BInstr) (b : List UInt8) (h : Emits (Binary.instr i) b) :
      Emits (Binary.instrs [i]) b := by
    simpa using OneFuncWriter.emits_instrs_cons h OneFuncWriter.emits_instrs_nil
  induction e with
  | size x =>
    exact single _ _ (by rw [Binary.instr]; exact emitsIndex 0x3f x)
  | grow x d ih =>
    exact OneFuncWriter.emits_instrs_append ih (single _ _ (by rw [Binary.instr]; exact emitsIndex 0x40 x))

theorem expression_bytes (e : Chain) :
    Emits (Binary.expr (resolved e)) (e.bytes ++ [0x0b]) ∧
      encExpr e.code = .ok (e.bytes ++ [0x0b]) :=
  ⟨OneFuncWriter.emits_expr (emitsCode e), by rw [encExpr, encodeCode]; rfl⟩

private theorem noHints (e : Chain) : Binary.hasHints (resolved e) = false := by
  induction e with
  | size x => simp [resolved, Binary.hasHints, Target.preorderList, Target.Instr.preorder]
  | grow x d ih =>
    rw [resolved, OneFuncWriter.hasHints_append, ih]
    simp [Binary.hasHints, Target.preorderList, Target.Instr.preorder]

private theorem attachEmpty (e : Chain) : Target.attachHints [] (resolved e) = .ok (resolved e) := by
  have aux (n : Nat) : (Target.attachList [] (resolved e) n).1 = resolved e := by
    induction e generalizing n with
    | size x => simp [resolved, Target.attachList, Target.attachInstr, Target.hintAt]
    | grow x d ih =>
      rw [resolved, OneFuncWriter.attachList_append, ih]
      simp [Target.attachList, Target.attachInstr, Target.hintAt]
  simp [Target.attachHints, aux]

private theorem emitBody (e : Chain) (he : Emits (Binary.expr (resolved e)) (e.bytes ++ [0x0b])) :
    Binary.codeBody { locals := [], body := resolved e } =
      pure { bytes := (0 :: (e.bytes ++ [0x0b])).toArray } := by
  have hl : Emits (Binary.vec (fun (x : Nat × Target.BValType) => do
      Binary.u32 x.1 "local count"; Binary.valType x.2) (Binary.coalesceLocals [])) [0] := by
    intro s
    with_unfolding_all rfl
  have h := emitRun (emitThen hl he)
  unfold Binary.codeBody Binary.sub
  simp only at h ⊢
  rw [h]; rfl

private theorem emitEntry (e : Chain) (h : (codeBody e).length < 2 ^ 32) :
    Emits (Binary.vec (fun (o : Binary.Out) => do Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList)
      [{ bytes := (0 :: (e.bytes ++ [0x0b])).toArray }]) (codeBody e) := by
  let entry := 0 :: (e.bytes ++ [0x0b])
  have len : entry.length < 2 ^ 32 := entryFits e h
  have hc : Emits (Binary.u32 1 "vector length") [1] := by
    simpa only [show encU 1 = [1] by cbv] using emitU32 "vector length" (n := 1) (by decide)
  have he : Emits (Binary.bytes entry) entry := fun _ => rfl
  have hn : Emits (pure ()) [] := fun s => by simp; rfl
  have hw := emitThen hc (emitThen (emitThen (emitU32 "body size" len) he) hn)
  simp only [List.append_nil] at hw
  change Emits (do
    Binary.u32 1 "vector length"
    (do Binary.u32 entry.toArray.size "body size"; Binary.bytes entry.toArray.toList)
    pure ()) _
  simpa only [List.size_toArray, List.toList_toArray, entry, codeBody, List.singleton_append] using hw

private theorem frame (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)
    (hn : ms ≠ []) (hb : Fits ms e) (he : Emits (Binary.expr (resolved e)) (e.bytes ++ [0x0b]))
    (hh : Binary.hasHints (resolved e) = false) (ha : Target.attachHints [] (resolved e) = .ok (resolved e)) :
    Binary.moduleBytes (payload ms a (resolved e)) = .ok ⟨(fileBytes ms a e).toArray⟩ := by
  have hne : (ms.map Bridge.toTargetMem).isEmpty = false := by cases ms <;> simp_all
  let ty := resultByte a
  have rt : Binary.run (Binary.vec Binary.recType (payload ms a (resolved e)).types) =
      .ok { bytes := [1, 0x60, 0, 1, ty].toArray } := by cases a <;> with_unfolding_all rfl
  have rf : Binary.run (Binary.vec (fun x => Binary.sIdx x "type index") [0]) =
      .ok { bytes := [1, 0].toArray } := by with_unfolding_all rfl
  have e0 : Emits (Binary.bytes header) header := fun _ => rfl
  have e1 := emitSection 1 rt (by simp)
  have e3 := emitSection 3 rf (by decide)
  have e5 := emitSection 5 (emitRun (emitMems ms hb.count)) hb.memories
  have e10 := emitSection 10 (emitRun (emitEntry e hb.code)) hb.code
  have en : Binary.nameSection {} true = pure () := by funext s; with_unfolding_all rfl
  unfold Emits at e0 e1 e3 e5 e10
  simp only [payload] at e1
  unfold header at e0
  unfold Binary.moduleBytes Binary.outputBytes Binary.run Binary.output
  simp [payload, hh, ha, emitBody e he, Binary.codeMetadataSection, Binary.hintPayloads,
    hne, e0, e1, e3, e5, e10, en, fileBytes, ty, header]
  simp only [bind, Except.bind, Except.map, Except.ok.injEq, ByteArray.mk.injEq]
  apply Array.ext'
  simp [show encU 5 = [5] by cbv, show encU 2 = [2] by cbv]

theorem bytes (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)
    (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) (hb : Fits ms e) :
    let bs := fileBytes ms a e
    Wasm.Binaryen.Exe.encodeModule? (core ms a e) = .ok bs ∧
    Binary.moduleBytes (payload ms a (resolved e)) = .ok ⟨bs.toArray⟩ ∧
    Bridge.encodeCore (core ms a e) = .ok ⟨bs.toArray⟩ ∧
    Wasm.Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok (core ms a e) ∧
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (ast ms a e) ∧
    ∀ b, Wasm.Binary.Core.Decode.decodeModule b = .ok (core ms a e) →
      Convert.decompileBytes b = .ok (ast ms a e) ∧ Wasm.Binary.Core.canonical? b = some bs := by
  have hn : ms ≠ [] := by
    rintro rfl
    cases e <;> simp [Chain.Typed] at ht
  let bs := fileBytes ms a e
  have hw := encode ms a e hv hb hn
  have hp := frame ms a e hn hb (expression_bytes e).1 (noHints e) (attachEmpty e)
  have hx : Bridge.encodeCore (core ms a e) = .ok ⟨bs.toArray⟩ := by
    unfold Bridge.encodeCore
    rw [Bridge.toTargetModule_toCoreModule (project ms a e)]
    exact hp
  have hmax : WithinLocalsLimit (core ms a e) := by
    intro f hf
    simp only [core, List.mem_singleton] at hf
    subst f
    exact Nat.zero_le _
  have hd := Decode.decodeModule_complete (b := ⟨bs.toArray⟩)
    (by simpa using encodeModule?_sound hw) hmax
  have hc := decompile ms a e hv ht
  refine ⟨hw, hp, hx, hd, decompileBytes_of_decode_decompile hd hc, fun b h => ?_⟩
  exact ⟨decompileBytes_of_decode_decompile h hc,
    canonical?_eq_some_iff.mpr ⟨core ms a e, by simp [decode?, h], hw⟩⟩

theorem payload_roundTrip (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)
    (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) (hb : Fits ms e) :
    let t := payload ms a (resolved e)
    let b := ByteArray.mk (fileBytes ms a e).toArray
    Bridge.encodeChecked { payload := t } = .ok b ∧ Bridge.decodeTarget b = .ok t := by
  obtain ⟨_, hw, _, hd, _⟩ := bytes ms a e hv ht hb
  have hp := project ms a e
  have hg := decode?_eq_some_iff'.mp (show decode? ⟨(fileBytes ms a e).toArray⟩ = some (core ms a e) by
    simp [decode?, hd])
  constructor
  · exact (Bridge.encodeChecked_eq_ok _ _).mpr ⟨_, _, hp, hw, hg⟩
  · exact (Bridge.decodeTarget_eq_ok _ _).mpr ⟨_, hg.1, hg.2, Bridge.toTargetModule_toCoreModule hp⟩

end

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrow
