module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeResolve
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEBlock

@[expose] public section

/-! # Proofs: resolve and Core projection of the block subprofile's lowered target

The five traversals of `OpTreeResolve` (sugar expansion and its check, resolution, hint
detachment, pre-order label and `ref.func` scans, and the Bridge) are extended with the block
case. A block `.block none (some (.valType (tval t))) b` resolves to an unlabelled binary block of
value type `t`, and the Bridge maps it to Core `block (result t) …`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeResolveP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve

/-- The resolved (binary-spelling) body. -/
def btBcode (t : IntType) : BTree → List Target.BInstr
  | .local k => [.localGet k.val]
  | .bin o a b => btBcode t a ++ btBcode t b ++ [.binOp (tnum t o)]
  | .blk e => [.block () (some (.valType (tvalB t))) (btBcode t e)]
where
  /-- The binary value type of `t`. -/
  tvalB : IntType → Target.BValType
    | .i32 => .i32
    | .i64 => .i64

/-- The Core body. -/
def btCode (t : IntType) (e : BTree) : List Instr := (e.toE t).code

theorem sugar_bt (t : IntType) : ∀ e : BTree, SugarExpand.instrs (btTcode t e) = btTcode t e
  | .local k => rfl
  | .bin o a b => by
    simp only [btTcode, sugar_instrs_append, sugar_bt t a, sugar_bt t b]
    rfl
  | .blk e => by
    simp only [btTcode, SugarExpand.instrs, SugarExpand.instr, sugar_bt t e, List.append_nil]

theorem check_bt (t : IntType) : ∀ e : BTree, SugarExpand.checkInstrs (btTcode t e) = .ok ()
  | .local k => rfl
  | .bin o a b => by
    simp only [btTcode, check_append, check_bt t a, check_bt t b]
    rfl
  | .blk e => by
    simp only [btTcode, SugarExpand.checkInstrs, SugarExpand.checkInstr, check_bt t e]
    rfl

theorem resolve_bt (t : IntType) (env : Resolve.Env)
    (hl : env.locals = #[some "x_0", some "x_1"]) :
    ∀ (e : BTree) (ls : Resolve.Labels) (st : Resolve.TypeUses),
      (Resolve.instrs env ls (btTcode t e)).run st = .ok (btBcode t e, st)
  | .local k, ls, st => by
    obtain ⟨k, hk⟩ := k
    match k, hk with
    | 0, _ =>
      simp only [btTcode, btBcode, localName_zero, Resolve.instrs, Resolve.instr,
        Resolve.plain, hl]
      rfl
    | 1, _ =>
      simp only [btTcode, btBcode, localName_one, Resolve.instrs, Resolve.instr,
        Resolve.plain, hl]
      rfl
  | .bin o a b, ls, st => by
    have hb := resolve_bt t env hl b ls st
    have hop : Resolve.instrs env ls [Target.Instr.binOp (tnum t o)] st =
        .ok ([.binOp (tnum t o)], st) := rfl
    simp only [btTcode, resolve_append, StateT.run_bind, resolve_bt t env hl a ls st]
    simp only [StateT.run] at hb
    simp only [bind, Except.bind, pure, Except.pure, StateT.pure, StateT.run, hb, hop, btBcode,
      List.append_assoc]
  | .blk e, ls, st => by
    have he := resolve_bt t env hl e (none :: ls) st
    simp only [StateT.run] at he
    cases t <;>
    simp only [btTcode, btBcode, btBcode.tvalB, Resolve.instrs, Resolve.instr, Resolve.blockType,
      Resolve.normBlockType, tval, Resolve.valType, StateT.run, bind, StateT.bind, pure,
      StateT.pure, StateT.lift, Except.bind, Except.pure, he, Resolve.valTypeFuel]

theorem detach_bt (t : IntType) : ∀ (e : BTree) (n : Nat),
    ∃ k, Target.detachList (btBcode t e) n = (btBcode t e, k, [])
  | .local k, n => ⟨_, rfl⟩
  | .bin o a b, n => by
    obtain ⟨ka, ha⟩ := detach_bt t a n
    obtain ⟨kb, hb⟩ := detach_bt t b ka
    refine ⟨kb + 1, ?_⟩
    simp only [btBcode, detach_append, ha, hb]
    simp [Target.detachList, Target.detachInstr]
  | .blk e, n => by
    obtain ⟨k, hk⟩ := detach_bt t e (n + 1)
    exact ⟨k, by simp [btBcode, Target.detachList, Target.detachInstr, hk]⟩

theorem detachHints_bt (t : IntType) (e : BTree) :
    Target.detachHints (btBcode t e) = (btBcode t e, []) := by
  obtain ⟨k, hk⟩ := detach_bt t e 0
  simp [Target.detachHints, hk]

/-! ## Pre-order scans -/

/-- Every pre-order instruction is a `local.get`, an operator, or an unlabelled block. -/
theorem mem_preorder_bt (t : IntType) : ∀ (e : BTree), ∀ i ∈ Target.preorderList (btTcode t e),
    (∃ x, i = .localGet x) ∨ (∃ op, i = .binOp op) ∨ (∃ bt b, i = .block none bt b)
  | .local k, i, h => by
    simp [btTcode, Target.preorderList, Target.Instr.preorder] at h; exact Or.inl ⟨_, h⟩
  | .bin o a b, i, h => by
    simp only [btTcode, preorder_append, List.mem_append] at h
    rcases h with (h | h) | h
    · exact mem_preorder_bt t a i h
    · exact mem_preorder_bt t b i h
    · simp [Target.preorderList, Target.Instr.preorder] at h; exact Or.inr (Or.inl ⟨_, h⟩)
  | .blk e, i, h => by
    simp only [btTcode, Target.preorderList, Target.Instr.preorder, List.append_nil,
      List.mem_cons] at h
    rcases h with h | h
    · exact Or.inr (Or.inr ⟨_, _, h⟩)
    · exact mem_preorder_bt t e i h

theorem labelNames_bt (t : IntType) (e : BTree) : Resolve.labelNames (btTcode t e) = [] := by
  unfold Resolve.labelNames
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  have hnone : ∀ l ∈ (Target.preorderList (btTcode t e)).filterMap (fun
      | .block l .. | .loop l .. | .if l .. | .tryTable l .. | .try l .. => some l
      | _ => none), l = none := by
    intro l hl
    rw [List.mem_filterMap] at hl
    obtain ⟨i, hi, hl⟩ := hl
    rcases mem_preorder_bt t e i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨bt, b, rfl⟩ <;>
      simp_all
  obtain ⟨l, k⟩ := p
  have := hnone l (List.fst_mem_of_mem_zipIdx hp)
  simp [this]

theorem refFuncs_bt (t : IntType) (e : BTree) : Resolve.refFuncs (btTcode t e) = [] := by
  unfold Resolve.refFuncs
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  rcases mem_preorder_bt t e i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨bt, b, rfl⟩ <;> rfl

/-! ## Bridge to Core -/

theorem toCore_bt (t : IntType) : ∀ e : BTree, Bridge.toCoreInstrs (btBcode t e) = .ok (btCode t e)
  | .local k => by
    obtain ⟨k, hk⟩ := k
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  | .bin o a b => by
    have ha := toCore_bt t a
    have hb := toCore_bt t b
    simp only [btCode] at ha hb ⊢
    simp only [btBcode, toCore_append, ha, hb, BTree.toE, ETree.code]
    cases t <;> cases o <;> (try rename_i s; cases s) <;> rfl
  | .blk e => by
    have he := toCore_bt t e
    simp only [btCode] at he ⊢
    cases t <;>
    simp [btBcode, btBcode.tvalB, BTree.toE, ETree.code, Bridge.toCoreInstrs, Bridge.toCoreInstr,
      Bridge.toCoreBlockType, Bridge.toCoreVal, he, bind, Except.bind]

/-! ## The module -/

theorem expandChecked_bt (t : IntType) (e : BTree) :
    SugarExpand.expandChecked (btLowered t e) = .ok (btLowered t e) := by
  simp only [SugarExpand.expandChecked, SugarExpand.check, btLowered,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, check_bt]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons, List.map_nil,
    SugarExpand.field, sugar_bt]

theorem resolve_bt_pure (t : IntType) (e : BTree) (env : Resolve.Env)
    (h : env.locals = #[some "x_0", some "x_1"]) :
    Resolve.instrs env [] (btTcode t e) = pure (btBcode t e) := by
  funext st
  exact resolve_bt t env h e [] st

/-- The resolver payload of `btLowered t e`. -/
def btPayload (t : IntType) (e : BTree) : Target.Module :=
  { basePayload t with code := [{ locals := [], body := btBcode t e }] }

theorem module_bt (t : IntType) (e : BTree) :
    (Resolve.module_ {} (btLowered t e)).map (·.payload) = .ok (btPayload t e) := by
  have hprep : Resolve.prepared {} (btLowered t e) = btLowered t e := by
    simp only [Resolve.prepared, ↓reduceIte, Resolve.declareRefs, btLowered]
    simp [refFuncs_bt, Resolve.fieldImports]
  unfold Resolve.module_
  simp only [expandChecked_bt, hprep, bind, Except.bind]
  simp only [btLowered, List.filterMap, List.zipIdx, List.forIn_cons, List.forIn_nil,
    localName_zero, localName_one, labelNames_bt, List.replicate_zero, List.map_cons,
    List.map_nil, List.nil_append, List.append_nil]
  simp only [resolve_bt_pure t e]
  simp only [stateT_bind_pure, detachHints_bt]
  cases t <;> with_unfolding_all rfl

theorem bridge_bt (t : IntType) (e : BTree) :
    ∃ l, Bridge.toCoreModule (btPayload t e) = .ok (treeMod t (btCode t e), l) := by
  have hf : (btPayload t e).functions = [0] := by cases t <;> with_unfolding_all rfl
  have hc : (btPayload t e).code = [{ locals := [], body := btBcode t e }] := rfl
  unfold Bridge.toCoreModule
  rw [hf, hc]
  simp only [Bridge.toCoreFuncs, toCore_bt]
  cases t <;> exact ⟨_, by with_unfolding_all rfl⟩

theorem bMod_eq (t : IntType) (e : BTree) : bMod t e = treeMod t (btCode t e) := by
  unfold bMod etreesMod etreesModL
  simp only [embedL, EFn.toL, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil]
  cases t <;> rfl

theorem resolveToCore_btLowered (t : IntType) (e : BTree) :
    resolveToCore (btLowered t e) = .ok (bMod t e) := by
  have hm := module_bt t e
  obtain ⟨l, hb⟩ := bridge_bt t e
  rw [bMod_eq]
  unfold resolveToCore
  cases h : Resolve.module_ {} (btLowered t e) with
  | error err => rw [h] at hm; cases hm
  | ok o =>
    rw [h] at hm
    have hp : o.payload = btPayload t e := by simpa [Except.map] using hm
    simp only [bind, Except.bind, hp, hb]
    rfl

theorem pipeline_bt_of (t : IntType) (e : BTree) (hr : e.NoRot = true) (hL : Task.lowerBT t e) :
    RoundTrip.pipeline (bMod t e) = .ok (bMod t e) := by
  obtain ⟨p, hp, hsame⟩ := roundTrip_sourcePrefix_noRot t e hr
  unfold RoundTrip.pipeline
  rw [hp]
  show RoundTrip.compileCore p = _
  rw [compileCore_eq, hL p hsame]
  exact resolveToCore_btLowered t e

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeResolveP
