module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeResolve

@[expose] public section

/-! # Proofs: resolution and Core projection of structured one-function bodies

See `Silmaril.Wasm.Wax.Full.Decompile.Param.STreeResolve.Thms` for the statements.
* The closure lemmas (`nil`, `append`, `localGet`, `binOp`, `block`, `ifElse`) build
  `ResolvesBody` node by node. They use `OpTreeResolve`'s append lemmas for each traversal. A
  `block` or `if` resolves its body under one more `none` label, which the invariant's
  quantification over label stacks covers.
* `module_of` unfolds production `Resolve.module_` once, as #9558's `if` proof does, but for any
  body with the invariant. It splits into the payload (`module_payload_of`) and the metadata and
  encoding (`module_meta_of`, which splits on `compactImports`; the import grouping is empty
  either way).
* `toCoreModule_of` is the Bridge on the one-function payload, given the body's Core code. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve

/-! ## Closure of the body invariant -/

theorem nil : ResolvesBody [] [] where
  sugar := rfl
  check := rfl
  resolve := fun _ _ _ _ => rfl
  detach := fun n => ⟨n, rfl⟩
  plain := by simp [Target.preorderList]

theorem append {b₁ b₂ : List Target.TInstr} {c₁ c₂ : List Target.BInstr}
    (h₁ : ResolvesBody b₁ c₁) (h₂ : ResolvesBody b₂ c₂) : ResolvesBody (b₁ ++ b₂) (c₁ ++ c₂) where
  sugar := by rw [sugar_instrs_append, h₁.sugar, h₂.sugar]
  check := by rw [check_append, h₁.check, h₂.check]; rfl
  resolve := by
    intro env ls st hl
    have e₁ := h₁.resolve env ls st hl
    have e₂ := h₂.resolve env ls st hl
    simp only [StateT.run] at e₁ e₂
    simp only [resolve_append, StateT.run, bind, StateT.bind, Except.bind, e₁, e₂, pure,
      StateT.pure, Except.pure]
  detach := by
    intro n
    obtain ⟨k₁, e₁⟩ := h₁.detach n
    obtain ⟨k₂, e₂⟩ := h₂.detach k₁
    exact ⟨k₂, by simp [detach_append, e₁, e₂]⟩
  plain := by
    intro i hi
    rw [preorder_append, List.mem_append] at hi
    rcases hi with hi | hi
    · exact h₁.plain i hi
    · exact h₂.plain i hi

theorem localGet (k : Fin 2) :
    ResolvesBody [.localGet (.id (Convert.localName k.val))] [.localGet k.val] where
  sugar := rfl
  check := rfl
  resolve := by
    intro env ls st hl
    obtain ⟨k, hk⟩ := k
    match k, hk with
    | 0, _ =>
      simp only [localName_zero, Resolve.instrs, Resolve.instr, Resolve.plain, hl]
      rfl
    | 1, _ =>
      simp only [localName_one, Resolve.instrs, Resolve.instr, Resolve.plain, hl]
      rfl
  detach := fun n => ⟨_, rfl⟩
  plain := by simp [Target.preorderList, Target.Instr.preorder, PlainNode]

theorem binOp (o : Silmaril.Wasm.IntBinOp) :
    ResolvesBody [.binOp (tnum .i32 o)] [.binOp (tnum .i32 o)] where
  sugar := rfl
  check := rfl
  resolve := fun _ _ _ _ => rfl
  detach := fun n => ⟨_, rfl⟩
  plain := by simp [Target.preorderList, Target.Instr.preorder, PlainNode]

theorem block {b : List Target.TInstr} {c : List Target.BInstr} (h : ResolvesBody b c) :
    ResolvesBody [valBlock .i32 b] [.block () (some (.valType .i32)) c] where
  sugar := by simp only [SugarExpand.instrs, SugarExpand.instr, h.sugar, List.append_nil]
  check := by simp only [SugarExpand.checkInstrs, SugarExpand.checkInstr, h.check]; rfl
  resolve := by
    intro env ls st hl
    have e := h.resolve env (none :: ls) st hl
    simp only [StateT.run] at e
    simp only [Resolve.instrs, Resolve.instr, Resolve.blockType, Resolve.normBlockType,
      tval, Resolve.valType, StateT.run, bind, StateT.bind, pure, StateT.pure, StateT.lift,
      Except.bind, Except.pure, e, Resolve.valTypeFuel]
  detach := by
    intro n
    obtain ⟨k, e⟩ := h.detach (n + 1)
    exact ⟨k, by simp [Target.detachList, Target.detachInstr, e]⟩
  plain := by
    intro i hi
    simp only [Target.preorderList, Target.Instr.preorder, List.append_nil,
      List.mem_cons] at hi
    rcases hi with rfl | hi
    · trivial
    · exact h.plain i hi

theorem ifElse {th el : List Target.TInstr} {ct ce : List Target.BInstr}
    (ht : ResolvesBody th ct) (he : ResolvesBody el ce) :
    ResolvesBody [valIf .i32 th el] [.if () (some (.valType .i32)) ct ce] where
  sugar := by
    simp only [SugarExpand.instrs, SugarExpand.instr, ht.sugar, he.sugar, List.append_nil]
  check := by
    simp only [SugarExpand.checkInstrs, SugarExpand.checkInstr, ht.check, he.check]; rfl
  resolve := by
    intro env ls st hl
    have et := ht.resolve env (none :: ls) st hl
    have ee := he.resolve env (none :: ls) st hl
    simp only [StateT.run] at et ee
    simp only [Resolve.instrs, Resolve.instr, Resolve.blockType, Resolve.normBlockType,
      tval, Resolve.valType, StateT.run, bind, StateT.bind, pure, StateT.pure, StateT.lift,
      Except.bind, Except.pure, et, ee, Resolve.valTypeFuel]
  detach := by
    intro n
    obtain ⟨k, et⟩ := ht.detach (n + 1)
    obtain ⟨k', ee⟩ := he.detach k
    exact ⟨k', by simp [Target.detachList, Target.detachInstr, et, ee]⟩
  plain := by
    intro i hi
    simp only [Target.preorderList, Target.Instr.preorder, List.append_nil,
      List.mem_cons, List.mem_append] at hi
    rcases hi with rfl | hi | hi
    · trivial
    · exact ht.plain i hi
    · exact he.plain i hi

/-! ## The module -/

theorem labelNames_of {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBody body bb) : Resolve.labelNames body = [] := by
  unfold Resolve.labelNames
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  have hnone : ∀ l ∈ (Target.preorderList body).filterMap (fun
      | .block l .. | .loop l .. | .if l .. | .tryTable l .. | .try l .. => some l
      | _ => none), l = none := by
    intro l hl
    rw [List.mem_filterMap] at hl
    obtain ⟨i, hi, hl⟩ := hl
    have hp := h.plain i hi
    cases i <;> simp_all [PlainNode] <;> split at hp <;> simp_all
  obtain ⟨l, k⟩ := p
  have := hnone l (List.fst_mem_of_mem_zipIdx hp)
  simp [this]

theorem refFuncs_of {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBody body bb) : Resolve.refFuncs body = [] := by
  unfold Resolve.refFuncs
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  have hp := h.plain i hi
  cases i <;> simp_all [PlainNode]

theorem detachHints_of {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBody body bb) : Target.detachHints bb = (bb, []) := by
  obtain ⟨k, hk⟩ := h.detach 0
  simp [Target.detachHints, hk]

theorem expandChecked_of {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBody body bb) :
    SugarExpand.expandChecked (oneFuncLowered .i32 body) = .ok (oneFuncLowered .i32 body) := by
  simp only [SugarExpand.expandChecked, SugarExpand.check, oneFuncLowered,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, h.check]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons, List.map_nil,
    SugarExpand.field, h.sugar]
  rfl

theorem resolve_pure_of {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBody body bb) (env : Resolve.Env) (hl : env.locals = #[some "x_0", some "x_1"]) :
    Resolve.instrs env [] body = pure bb := by
  funext st
  exact h.resolve env [] st hl

theorem prepared_of (o : Resolve.Options) {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBody body bb) :
    Resolve.prepared o (oneFuncLowered .i32 body) = oneFuncLowered .i32 body := by
  unfold Resolve.prepared
  split
  · simp only [Resolve.declareRefs, oneFuncLowered, typesField, funcTypeUse]
    simp [refFuncs_of h, Resolve.fieldImports]
  · rfl

theorem module_payload_of (o : Resolve.Options) {body : List Target.TInstr}
    {bb : List Target.BInstr} (h : ResolvesBody body bb) :
    (Resolve.module_ o (oneFuncLowered .i32 body)).map (·.payload) = .ok (oneFuncPayload bb) := by
  unfold Resolve.module_
  simp only [expandChecked_of h, prepared_of o h, bind, Except.bind]
  simp only [oneFuncLowered, typesField, funcTypeUse, List.filterMap, List.zipIdx,
    List.forIn_cons, List.forIn_nil, localName_zero, localName_one, labelNames_of h,
    List.replicate_zero, List.map_cons, List.map_nil, List.nil_append, List.append_nil]
  simp only [resolve_pure_of h]
  simp only [stateT_bind_pure, detachHints_of h]
  with_unfolding_all rfl

theorem module_meta_of (o : Resolve.Options) {body : List Target.TInstr}
    {bb : List Target.BInstr} (h : ResolvesBody body bb) :
    (Resolve.module_ o (oneFuncLowered .i32 body)).map (fun r => (r.metadata, r.encoding)) =
      .ok ({ names := oneFuncNames }, {}) := by
  obtain ⟨ci, dr⟩ := o
  unfold Resolve.module_
  simp only [expandChecked_of h, prepared_of _ h, bind, Except.bind]
  simp only [oneFuncLowered, typesField, funcTypeUse, List.filterMap, List.zipIdx,
    List.forIn_cons, List.forIn_nil, localName_zero, localName_one, labelNames_of h,
    List.replicate_zero, List.map_cons, List.map_nil, List.nil_append, List.append_nil]
  simp only [resolve_pure_of h]
  simp only [stateT_bind_pure, detachHints_of h]
  cases ci <;> with_unfolding_all rfl

/-- **Production resolution** of the one-function module around a body with the invariant. -/
theorem module_of (o : Resolve.Options) {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBody body bb) :
    Resolve.module_ o (oneFuncLowered .i32 body) = .ok (oneFuncOut bb) := by
  have hp := module_payload_of o h
  have hm := module_meta_of o h
  cases hr : Resolve.module_ o (oneFuncLowered .i32 body) with
  | error err => rw [hr] at hp; cases hp
  | ok r =>
    rw [hr] at hp hm
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hp hm
    obtain ⟨payload, metadata, encoding⟩ := r
    simp only at hp hm
    rw [hp, hm.1, hm.2]
    rfl

/-! ## Core projection -/

theorem toCore_localGet (k : Fin 2) :
    Bridge.toCoreInstrs [.localGet k.val] = .ok [.localGet ⟨Convert.idx k.val⟩] := by
  obtain ⟨k, hk⟩ := k
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl

theorem toCore_binOp (o : Silmaril.Wasm.IntBinOp) :
    Bridge.toCoreInstrs [.binOp (tnum .i32 o)] = .ok [.intBinOp .i32 o] := by
  cases o <;> (try rename_i s; cases s) <;> rfl

theorem toCore_block {c : List Target.BInstr} {code : List Instr}
    (h : Bridge.toCoreInstrs c = .ok code) :
    Bridge.toCoreInstrs [.block () (some (.valType .i32)) c] =
      .ok [.block (.value (.num (.int .i32))) code] := by
  simp [Bridge.toCoreInstrs, Bridge.toCoreInstr, Bridge.toCoreBlockType, Bridge.toCoreVal, h,
    bind, Except.bind]

theorem toCore_if {ct ce : List Target.BInstr} {codet codee : List Instr}
    (ht : Bridge.toCoreInstrs ct = .ok codet) (he : Bridge.toCoreInstrs ce = .ok codee) :
    Bridge.toCoreInstrs [.if () (some (.valType .i32)) ct ce] =
      .ok [.if_ (.value (.num (.int .i32))) codet codee] := by
  simp [Bridge.toCoreInstrs, Bridge.toCoreInstr, Bridge.toCoreBlockType, Bridge.toCoreVal, ht, he,
    bind, Except.bind]

theorem toCore_app {c₁ c₂ : List Target.BInstr} {k₁ k₂ : List Instr}
    (h₁ : Bridge.toCoreInstrs c₁ = .ok k₁) (h₂ : Bridge.toCoreInstrs c₂ = .ok k₂) :
    Bridge.toCoreInstrs (c₁ ++ c₂) = .ok (k₁ ++ k₂) := by
  rw [toCore_append, h₁, h₂]; rfl

/-- **Core projection** of the one-function payload. -/
theorem toCoreModule_of {bb : List Target.BInstr} {code : List Instr}
    (h : Bridge.toCoreInstrs bb = .ok code) :
    Bridge.toCoreModule (oneFuncPayload bb) = .ok (treeMod .i32 code, {}) := by
  have hf : (oneFuncPayload bb).functions = [0] := rfl
  have hc : (oneFuncPayload bb).code = [{ locals := [], body := bb }] := rfl
  unfold Bridge.toCoreModule
  rw [hf, hc]
  simp only [Bridge.toCoreFuncs, h]
  with_unfolding_all rfl

theorem resolveToCore_of {body : List Target.TInstr} {bb : List Target.BInstr} {code : List Instr}
    (h : ResolvesBody body bb) (hc : Bridge.toCoreInstrs bb = .ok code) :
    resolveToCore (oneFuncLowered .i32 body) = .ok (treeMod .i32 code) := by
  unfold resolveToCore
  rw [module_of {} h]
  simp only [bind, Except.bind, oneFuncOut, toCoreModule_of hc]
  rfl

/-! ## The `STree` instance -/

open Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter in
theorem resolves_st : ∀ e : STree, ResolvesBody (stTcode e) (stBcode e)
  | .local k => localGet k
  | .bin o a b => append (append (resolves_st a) (resolves_st b)) (binOp o)
  | .blk e => block (resolves_st e)
  | .ite c a b => append (resolves_st c) (ifElse (resolves_st a) (resolves_st b))

open Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter in
theorem core_st : ∀ e : STree, Bridge.toCoreInstrs (stBcode e) = .ok (stCode e)
  | .local k => toCore_localGet k
  | .bin o a b => toCore_app (toCore_app (core_st a) (core_st b)) (toCore_binOp o)
  | .blk e => toCore_block (core_st e)
  | .ite c a b => toCore_app (core_st c) (toCore_if (core_st a) (core_st b))

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeResolveP
