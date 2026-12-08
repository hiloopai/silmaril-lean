module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeResolve

@[expose] public section

/-! # Proofs: resolve and Core projection of the `if` model

See `Silmaril.Wasm.Wax.Full.Decompile.Param.IteResolve.Thms` for the statements. The traversals
are those of `BTreeResolve` (#9451) on the condition and the two branches: sugar expansion and
its check, resolution, hint detachment, the pre-order label and `ref.func` scans, and the
Bridge. The one new node is the unlabelled value `if`. It resolves under one more `none` label to
a binary `if` of value type `i32`, and the Bridge maps it to Core `if (result i32) … else …`.

`module_it` (payload) and `module_it_meta` (metadata and encoding) unfold production
`Resolve.module_` once. The only option-dependent step is the import grouping, which is empty
either way, so `module_it_meta` splits on `compactImports`. `resolve_itLowered` combines the
two. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteResolveP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeResolveP

theorem bcode32_eq : ∀ e : BTree, e.bcode32 = btBcode .i32 e
  | .local k => rfl
  | .bin o a b => by simp only [BTree.bcode32, btBcode, bcode32_eq a, bcode32_eq b]
  | .blk e => by simp only [BTree.bcode32, btBcode, btBcode.tvalB, bcode32_eq e]

/-- The lowered body. -/
abbrev itTcode (c a b : BTree) : List Target.TInstr := iteTopTcode .i32 c a b

theorem sugar_it (c a b : BTree) : SugarExpand.instrs (itTcode c a b) = itTcode c a b := by
  simp only [itTcode, iteTopTcode, valIf, sugar_instrs_append, sugar_bt]
  simp only [SugarExpand.instrs, SugarExpand.instr, sugar_bt, List.append_nil]

theorem check_it (c a b : BTree) : SugarExpand.checkInstrs (itTcode c a b) = .ok () := by
  simp only [itTcode, iteTopTcode, valIf, check_append, check_bt]
  simp only [SugarExpand.checkInstrs, SugarExpand.checkInstr, check_bt]
  rfl

theorem resolve_it (c a b : BTree) (env : Resolve.Env)
    (hl : env.locals = #[some "x_0", some "x_1"]) (ls : Resolve.Labels) (st : Resolve.TypeUses) :
    (Resolve.instrs env ls (itTcode c a b)).run st = .ok (itBcode c a b, st) := by
  have ha := resolve_bt .i32 env hl a (none :: ls) st
  have hb := resolve_bt .i32 env hl b (none :: ls) st
  simp only [StateT.run] at ha hb
  simp only [itTcode, iteTopTcode, valIf, resolve_append, StateT.run_bind,
    resolve_bt .i32 env hl c ls st]
  simp only [bind, Except.bind, pure, Except.pure, StateT.pure, StateT.run, itBcode,
    bcode32_eq]
  simp only [Resolve.instrs, Resolve.instr, Resolve.blockType, Resolve.normBlockType, tval,
    Resolve.valType, bind, StateT.bind, pure, StateT.pure, StateT.lift, Except.bind,
    Except.pure, ha, hb, Resolve.valTypeFuel]

theorem detachHints_it (c a b : BTree) :
    Target.detachHints (itBcode c a b) = (itBcode c a b, []) := by
  obtain ⟨kc, hc⟩ := detach_bt .i32 c 0
  obtain ⟨ka, ha⟩ := detach_bt .i32 a (kc + 1)
  obtain ⟨kb, hb⟩ := detach_bt .i32 b ka
  simp only [itBcode, bcode32_eq]
  simp [Target.detachHints, detach_append, hc, Target.detachList, Target.detachInstr, ha, hb]

theorem mem_preorder_it (c a b : BTree) : ∀ i ∈ Target.preorderList (itTcode c a b),
    (∃ x, i = .localGet x) ∨ (∃ op, i = .binOp op) ∨ (∃ bt b, i = .block none bt b) ∨
      (∃ bt th el, i = .if none bt th el) := by
  intro i h
  simp only [itTcode, iteTopTcode, valIf, preorder_append, List.mem_append] at h
  rcases h with h | h
  · rcases mem_preorder_bt .i32 c i h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · simp only [Target.preorderList, Target.Instr.preorder, List.append_nil, List.mem_cons,
      List.mem_append] at h
    rcases h with h | h | h
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, h⟩))
    · rcases mem_preorder_bt .i32 a i h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases mem_preorder_bt .i32 b i h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))

theorem labelNames_it (c a b : BTree) : Resolve.labelNames (itTcode c a b) = [] := by
  unfold Resolve.labelNames
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  have hnone : ∀ l ∈ (Target.preorderList (itTcode c a b)).filterMap (fun
      | .block l .. | .loop l .. | .if l .. | .tryTable l .. | .try l .. => some l
      | _ => none), l = none := by
    intro l hl
    rw [List.mem_filterMap] at hl
    obtain ⟨i, hi, hl⟩ := hl
    rcases mem_preorder_it c a b i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨bt, b, rfl⟩ |
      ⟨bt, th, el, rfl⟩ <;> simp_all
  obtain ⟨l, k⟩ := p
  have := hnone l (List.fst_mem_of_mem_zipIdx hp)
  simp [this]

theorem refFuncs_it (c a b : BTree) : Resolve.refFuncs (itTcode c a b) = [] := by
  unfold Resolve.refFuncs
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  rcases mem_preorder_it c a b i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨bt, b, rfl⟩ |
    ⟨bt, th, el, rfl⟩ <;> rfl

theorem toCore_it (c a b : BTree) :
    Bridge.toCoreInstrs (itBcode c a b) = .ok (iteTopCode .i32 c a b) := by
  have hc := toCore_bt .i32 c
  have ha := toCore_bt .i32 a
  have hb := toCore_bt .i32 b
  simp only [btCode] at hc ha hb
  simp only [itBcode, bcode32_eq, toCore_append, hc, iteTopCode]
  simp [Bridge.toCoreInstrs, Bridge.toCoreInstr, Bridge.toCoreBlockType, Bridge.toCoreVal, ha, hb,
    bind, Except.bind, pure, Except.pure]

theorem expandChecked_it (c a b : BTree) :
    SugarExpand.expandChecked (itLowered c a b) = .ok (itLowered c a b) := by
  simp only [SugarExpand.expandChecked, SugarExpand.check, itLowered, oneFuncLowered,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, check_it]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons, List.map_nil,
    SugarExpand.field, sugar_it]
  rfl

theorem resolve_it_pure (c a b : BTree) (env : Resolve.Env)
    (h : env.locals = #[some "x_0", some "x_1"]) :
    Resolve.instrs env [] (itTcode c a b) = pure (itBcode c a b) := by
  funext st
  exact resolve_it c a b env h [] st

theorem prepared_it (o : Resolve.Options) (c a b : BTree) :
    Resolve.prepared o (itLowered c a b) = itLowered c a b := by
  unfold Resolve.prepared
  split
  · simp only [Resolve.declareRefs, itLowered, oneFuncLowered, typesField, funcTypeUse]
    simp [refFuncs_it, Resolve.fieldImports]
  · rfl

/-- **Production resolution** of the lowered `if` model, under any resolver options. -/
theorem module_it (o : Resolve.Options) (c a b : BTree) :
    (Resolve.module_ o (itLowered c a b)).map (·.payload) = .ok (itPayload c a b) := by
  unfold Resolve.module_
  simp only [expandChecked_it, prepared_it, bind, Except.bind]
  simp only [itLowered, oneFuncLowered, typesField, funcTypeUse, List.filterMap, List.zipIdx,
    List.forIn_cons, List.forIn_nil, localName_zero, localName_one, labelNames_it,
    List.replicate_zero, List.map_cons, List.map_nil, List.nil_append, List.append_nil]
  simp only [resolve_it_pure c a b]
  simp only [stateT_bind_pure, detachHints_it]
  with_unfolding_all rfl

/-- The metadata and encoding. -/
theorem module_it_meta (o : Resolve.Options) (c a b : BTree) :
    (Resolve.module_ o (itLowered c a b)).map (fun r => (r.metadata, r.encoding)) =
      .ok (itMetadata, {}) := by
  obtain ⟨ci, dr⟩ := o
  unfold Resolve.module_
  simp only [expandChecked_it, prepared_it, bind, Except.bind]
  simp only [itLowered, oneFuncLowered, typesField, funcTypeUse, List.filterMap, List.zipIdx,
    List.forIn_cons, List.forIn_nil, localName_zero, localName_one, labelNames_it,
    List.replicate_zero, List.map_cons, List.map_nil, List.nil_append, List.append_nil]
  simp only [resolve_it_pure c a b]
  simp only [stateT_bind_pure, detachHints_it]
  cases ci <;> with_unfolding_all rfl

/-- **Production resolution** of the lowered `if` model: the explicit output `itOutput c a b`,
under any resolver options. -/
theorem resolve_itLowered (o : Resolve.Options) (c a b : BTree) :
    Resolve.module_ o (itLowered c a b) = .ok (itOutput c a b) := by
  have hp := module_it o c a b
  have hm := module_it_meta o c a b
  cases h : Resolve.module_ o (itLowered c a b) with
  | error err => rw [h] at hp; cases hp
  | ok r =>
    rw [h] at hp hm
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hp hm
    obtain ⟨payload, metadata, encoding⟩ := r
    simp only at hp hm
    rw [hp, hm.1, hm.2]
    rfl

/-- **Core projection** of the resolved payload: exactly `iMod c a b`. -/
theorem toCoreModule_itPayload (c a b : BTree) :
    Bridge.toCoreModule (itPayload c a b) = .ok (iMod c a b, {}) := by
  have hf : (itPayload c a b).functions = [0] := rfl
  have hc : (itPayload c a b).code = [{ locals := [], body := itBcode c a b }] := rfl
  rw [iMod_eq]
  unfold Bridge.toCoreModule
  rw [hf, hc]
  simp only [Bridge.toCoreFuncs, toCore_it]
  with_unfolding_all rfl

/-- `resolveToCore` (`RoundTrip.compileCore` after lowering) of the lowered `if` model. -/
theorem resolveToCore_itLowered (c a b : BTree) :
    resolveToCore (itLowered c a b) = .ok (iMod c a b) := by
  unfold resolveToCore
  rw [resolve_itLowered]
  simp only [bind, Except.bind, itOutput, toCoreModule_itPayload]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteResolveP
