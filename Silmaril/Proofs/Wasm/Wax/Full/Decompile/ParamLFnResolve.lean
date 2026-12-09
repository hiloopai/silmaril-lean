module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFn.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDResolve
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeDriver
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTree.Thms

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: resolve and Core projection of `lLowered`

This follows `ParamDResolve.resolveToCore_dLowered` (#8897) with `LTree` code. `lbcode` and its
resolution, sugar, check, detach and `toCore` lemmas are `OpTreeResolve`'s, for leaves over any
local of `dSpace (2 + nl)`. The module and bridge steps reuse `DResolve`'s generic lemmas
(`resolve_dSpace`, `mapM_valType`, `named_d`, `toCore_local`, `mapRes_replicate`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLFnResolve

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PwResolveP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DResolveP

/-- The resolved (binary-spelling) code of an `LTree`. -/
def lbcode {m : Nat} (t : IntType) : LTree m → List Target.BInstr
  | .local k => [.localGet k.val]
  | .bin o a b => lbcode t a ++ lbcode t b ++ [.binOp (tnum t o)]

theorem resolve_ltcode_of {m : Nat} (t : IntType) (env : Resolve.Env)
    (hk : ∀ k : Fin m, env.locals.resolve "local" (.id (Convert.localName k.val)) = .ok k.val) :
    ∀ (e : LTree m) (st : Resolve.TypeUses),
      (Resolve.instrs env [] (e.tcode t)).run st = .ok (lbcode t e, st)
  | .local k, st => by
    simp only [LTree.tcode, lbcode, Resolve.instrs, Resolve.instr, Resolve.plain, hk k]
    rfl
  | .bin o a b, st => by
    have hb : Resolve.instrs env [] (LTree.tcode t b) st = .ok (lbcode t b, st) :=
      resolve_ltcode_of t env hk b st
    have hop : Resolve.instrs env [] [Target.Instr.binOp (tnum t o)] st =
        .ok ([.binOp (tnum t o)], st) := rfl
    simp only [LTree.tcode, resolve_append, StateT.run_bind, resolve_ltcode_of t env hk a st]
    simp only [bind, Except.bind, pure, Except.pure, StateT.pure, StateT.run, hb, hop, lbcode,
      List.append_assoc]

theorem sugar_ltcode {m : Nat} (t : IntType) :
    ∀ e : LTree m, SugarExpand.instrs (e.tcode t) = e.tcode t
  | .local k => rfl
  | .bin o a b => by
    simp only [LTree.tcode, sugar_instrs_append, sugar_ltcode t a, sugar_ltcode t b]
    rfl

theorem check_ltcode {m : Nat} (t : IntType) :
    ∀ e : LTree m, SugarExpand.checkInstrs (e.tcode t) = .ok ()
  | .local k => rfl
  | .bin o a b => by
    simp only [LTree.tcode, check_append, check_ltcode t a, check_ltcode t b]
    rfl

theorem detach_lbcode {m : Nat} (t : IntType) : ∀ (e : LTree m) (n : Nat),
    Target.detachList (lbcode t e) n = (lbcode t e, n + (lbcode t e).length, [])
  | .local k, n => rfl
  | .bin o a b, n => by
    simp only [lbcode, detach_append, detach_lbcode t a, detach_lbcode t b]
    simp [Target.detachList, Target.detachInstr]
    omega

theorem toCore_lbcode {m : Nat} (t : IntType) (hm : m ≤ 2 ^ 32) :
    ∀ e : LTree m, Bridge.toCoreInstrs (lbcode t e) = .ok (e.code t)
  | .local k => by
    simp only [lbcode, LTree.code]
    exact (toCore_local (Nat.lt_of_lt_of_le k.isLt hm)).2
  | .bin o a b => by
    simp only [lbcode, LTree.code, toCore_append, toCore_lbcode t hm a, toCore_lbcode t hm b]
    cases t <;> cases o <;> (try rename_i s; cases s) <;> rfl

/-- One write's text, resolved and Core code. -/
def wTL {m : Nat} (t : IntType) (w : Nat × LTree m) : List Target.TInstr :=
  w.2.tcode t ++ [.localSet (.id (Convert.localName w.1))]
def wBL {m : Nat} (t : IntType) (w : Nat × LTree m) : List Target.BInstr :=
  lbcode t w.2 ++ [.localSet w.1]
def wCL {m : Nat} (t : IntType) (w : Nat × LTree m) : List Instr :=
  w.2.code t ++ [.localSet ⟨Convert.idx w.1⟩]

/-- The writes with their index forgotten to `Nat`. -/
def lws (f : LFn) : List (Nat × LTree (2 + f.nl)) := f.ws.map fun w => (w.1.val, w.2)

def lBcode (f : LFn) : List Target.BInstr := (lws f).flatMap (wBL f.t) ++ lbcode f.t f.e
def lCode (f : LFn) : List Instr := (lws f).flatMap (wCL f.t) ++ f.e.code f.t

/-- The resolver payload of `lLowered f`. -/
def lPayload (f : LFn) : Target.Module :=
  { basePayload f.t with code := [{ locals := List.replicate f.nl (bval f.t), body := lBcode f }] }

/-- The Core module. -/
def lCore (f : LFn) : Module :=
  { treeMod f.t (lCode f) with
    funcs := [Func.mk ⟨⟨0, by decide⟩⟩ (List.replicate f.nl (.num (.int f.t))) (lCode f)] }

theorem lTcode_eq (f : LFn) : lTcode f = (lws f).flatMap (wTL f.t) ++ f.e.tcode f.t := rfl

theorem resolve_l (f : LFn) (env : Resolve.Env) (hl : env.locals = (dSpace (2 + f.nl)).toArray) :
    Resolve.instrs env [] (lTcode f) = pure (lBcode f) := by
  have hk : ∀ k, k < 2 + f.nl →
      env.locals.resolve "local" (.id (Convert.localName k)) = .ok k :=
    fun k hk => hl ▸ Param.DResolveP.resolve_dSpace hk
  have hkF : ∀ k : Fin (2 + f.nl),
      env.locals.resolve "local" (.id (Convert.localName k.val)) = .ok k.val :=
    fun k => hk k.val k.isLt
  have hw : ∀ (ws : List (Nat × LTree (2 + f.nl))), (∀ w ∈ ws, w.1 < 2 + f.nl) →
      ∀ st : Resolve.TypeUses,
      (Resolve.instrs env [] (ws.flatMap (wTL f.t))).run st = .ok (ws.flatMap (wBL f.t), st) := by
    intro ws
    induction ws with
    | nil => intro _ st; rfl
    | cons w ws ih =>
      intro hr st
      have ha := resolve_ltcode_of f.t env hkF w.2 st
      have hs := (resolve_local1 env w.1 (hk _ (hr w (by simp))) st).1
      have hr' := ih (fun w' hw' => hr w' (by simp [hw'])) st
      simp only [List.flatMap_cons, wTL, wBL, resolve_append, StateT.run_bind, ha]
      simp only [bind, Except.bind, pure, Except.pure, StateT.pure, StateT.run] at hs hr' ⊢
      rw [hs]; dsimp only; rw [hr']
  funext st
  have h1 := hw (lws f) (fun w hw' => by
    simp only [lws, List.mem_map] at hw'; obtain ⟨w', -, rfl⟩ := hw'; exact w'.1.isLt) st
  have h2 := resolve_ltcode_of f.t env hkF f.e st
  rw [lTcode_eq, resolve_append]
  simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, StateT.run]
    at h1 h2 ⊢
  rw [h1]
  simp only [h2]
  rfl

theorem expandChecked_l (f : LFn) :
    SugarExpand.expandChecked (lLowered f) = .ok (lLowered f) := by
  have hsw : ∀ ws : List (Nat × LTree (2 + f.nl)),
      SugarExpand.instrs (ws.flatMap (wTL f.t)) = ws.flatMap (wTL f.t) ∧
      SugarExpand.checkInstrs (ws.flatMap (wTL f.t)) = .ok () := by
    intro ws
    induction ws with
    | nil => exact ⟨rfl, rfl⟩
    | cons w ws ih =>
      simp only [List.flatMap_cons, wTL, sugar_instrs_append, check_append, sugar_ltcode,
        check_ltcode, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  have hc : SugarExpand.checkInstrs (lTcode f) = .ok () := by
    rw [lTcode_eq, check_append, (hsw _).2]; simp [check_ltcode]; rfl
  have hsu : SugarExpand.instrs (lTcode f) = lTcode f := by
    rw [lTcode_eq, sugar_instrs_append, (hsw _).1, sugar_ltcode]
  simp only [SugarExpand.expandChecked, SugarExpand.check, lLowered,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, hc]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons, List.map_nil,
    SugarExpand.field, hsu]

theorem filterMap_l (f : LFn) {β : Type}
    (g : Target.TInstr → Option β) (h1 : ∀ x, g (.localGet x) = none)
    (h2 : ∀ op, g (.binOp op) = none) (h3 : ∀ x, g (.localSet x) = none) :
    (lTcode f).filterMap g = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  rcases ParamLTreeDriver.mem_dlTcode _ _ _ i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨x, rfl⟩
  · exact h1 x
  · exact h2 op
  · exact h3 x

theorem preorder_l (f : LFn) : Target.preorderList (lTcode f) = lTcode f :=
  ParamLTreeDriver.preorder_flat _ (ParamLTreeDriver.mem_dlTcode _ _ _)

theorem labelNames_l (f : LFn) : Resolve.labelNames (lTcode f) = [] := by
  unfold Resolve.labelNames
  rw [preorder_l, filterMap_l f _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]; rfl

theorem refFuncs_l (f : LFn) : Resolve.refFuncs (lTcode f) = [] := by
  unfold Resolve.refFuncs
  rw [preorder_l, filterMap_l f _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]

theorem detachHints_l (f : LFn) : Target.detachHints (lBcode f) = (lBcode f, []) := by
  have hs : ∀ (ws : List (Nat × LTree (2 + f.nl))) (n : Nat),
      Target.detachList (ws.flatMap (wBL f.t)) n =
        (ws.flatMap (wBL f.t), n + (ws.flatMap (wBL f.t)).length, []) := by
    intro ws
    induction ws with
    | nil => intro n; simp [Target.detachList]
    | cons w ws ih =>
      intro n
      simp only [List.flatMap_cons, wBL, detach_append, detach_lbcode, ih]
      simp [Target.detachList, Target.detachInstr]
      omega
  simp [Target.detachHints, lBcode, detach_append, hs, detach_lbcode]

theorem lsp_l (f : LFn) :
    [some (Convert.localName 0), some (Convert.localName 1)] ++ (dlLocals f.t f.nl).map (·.1) =
      dSpace (2 + f.nl) := by
  rw [dSpace, List.range_add, List.map_append, List.map_map, dlLocals, List.map_map]
  rfl

theorem dlLocals_ty (f : LFn) : ∀ p ∈ dlLocals f.t f.nl, p.2 = tval f.t := by
  intro p hp; simp only [dlLocals, List.mem_map] at hp; obtain ⟨_, _, rfl⟩ := hp; rfl

theorem dlLocals_length (f : LFn) : (dlLocals f.t f.nl).length = f.nl := by simp [dlLocals]

theorem module_lLowered (f : LFn) :
    (Resolve.module_ {} (lLowered f)).map (·.payload) = .ok (lPayload f) := by
  have hprep : Resolve.prepared {} (lLowered f) = lLowered f := by
    simp only [Resolve.prepared, ↓reduceIte, Resolve.declareRefs, lLowered]
    simp [refFuncs_l, Resolve.fieldImports]
  unfold Resolve.module_
  simp only [expandChecked_l, hprep, bind, Except.bind]
  simp only [lLowered, List.filterMap, List.zipIdx, List.forIn_cons, List.forIn_nil,
    labelNames_l, List.replicate_zero, List.map_cons,
    List.map_nil, List.nil_append]
  simp only [lsp_l, named_d, mapM_valType _ f.t (dlLocals f.t f.nl) (dlLocals_ty f),
    dlLocals_length]
  simp only [resolve_l f]
  simp only [stateT_bind_pure, detachHints_l]
  unfold lPayload
  generalize Resolve.named (dSpace (2 + f.nl)).toArray = N
  generalize dlLocals f.t f.nl = L
  generalize lTcode f = T
  generalize lBcode f = B
  generalize List.replicate f.nl (bval f.t) = LS
  generalize f.t = t
  cases t <;> with_unfolding_all rfl

theorem toCore_l (f : LFn) : Bridge.toCoreInstrs (lBcode f) = .ok (lCode f) := by
  have hm : 2 + f.nl ≤ 2 ^ 32 := by have := f.bounded; omega
  have hb : ∀ k, k < 2 + f.nl → k < 2 ^ 32 := fun k hk => by have := f.bounded; omega
  have hs : ∀ ws : List (Nat × LTree (2 + f.nl)), (∀ w ∈ ws, w.1 < 2 + f.nl) →
      Bridge.toCoreInstrs (ws.flatMap (wBL f.t)) = .ok (ws.flatMap (wCL f.t)) := by
    intro ws
    induction ws with
    | nil => intro _; rfl
    | cons w ws ih =>
      intro hr
      simp only [List.flatMap_cons, wBL, wCL, toCore_append, toCore_lbcode f.t hm,
        ih (fun w' hw' => hr w' (by simp [hw'])), (toCore_local (hb _ (hr w (by simp)))).1]
      rfl
  have hr : ∀ w ∈ lws f, w.1 < 2 + f.nl := by
    intro w hw; simp only [lws, List.mem_map] at hw; obtain ⟨w', -, rfl⟩ := hw; exact w'.1.isLt
  simp only [lBcode, lCode, toCore_append, hs _ hr, toCore_lbcode f.t hm]; rfl

theorem bridge_l (f : LFn) : ∃ l, Bridge.toCoreModule (lPayload f) = .ok (lCore f, l) := by
  have hf : (lPayload f).functions = [0] := by
    unfold lPayload; generalize f.t = t; cases t <;> with_unfolding_all rfl
  have hc : (lPayload f).code = [{ locals := List.replicate f.nl (bval f.t), body := lBcode f }] :=
    rfl
  unfold Bridge.toCoreModule
  rw [hf, hc]
  simp only [Bridge.toCoreFuncs, toCore_l, mapRes_replicate]
  unfold lPayload lCore
  generalize lCode f = C
  generalize f.nl = n
  generalize f.t = t
  cases t <;> exact ⟨_, by with_unfolding_all rfl⟩

theorem lMod_eq (f : LFn) : lMod f = lCore f := by
  have hcode : f.toX.toB.code = lCode f := by
    simp only [XFnL.toB, LFn.toX, lCode, lws, List.flatMap_map, LTree.code_toX]
    congr 1
    · congr 1
      funext w
      simp only [xsetCode, wCL, LTree.code_toX]
  unfold lMod xtreesModL lCore
  simp only [bfnMod, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, hcode]
  simp only [XFnL.toB, LFn.toX, List.map_replicate]
  generalize lCode f = C
  rcases f with ⟨t, n, ws, e, hb⟩
  cases t <;> rfl

/-- **Resolution and Core projection** of the `LFn` lowered target. -/
theorem resolveToCore_lLowered (f : LFn) : resolveToCore (lLowered f) = .ok (lMod f) := by
  have hm := module_lLowered f
  obtain ⟨l, hb⟩ := bridge_l f
  rw [lMod_eq]
  unfold resolveToCore
  cases h : Resolve.module_ {} (lLowered f) with
  | error err => rw [h] at hm; cases hm
  | ok o =>
    rw [h] at hm
    have hp : o.payload = lPayload f := by simpa [Except.map] using hm
    simp only [bind, Except.bind, hp, hb]
    rfl

/-- **The production pipeline returns the module**, given the lowering premise. -/
theorem pipeline_l_of (f : LFn) (hL : Task.lowerL f) :
    RoundTrip.pipeline (lMod f) = .ok (lMod f) := by
  obtain ⟨p, hp, hsame⟩ := roundTrip_sourcePrefix_l f
  unfold RoundTrip.pipeline
  rw [hp]
  show RoundTrip.compileCore p = _
  rw [compileCore_eq, hL p hsame]
  exact resolveToCore_lLowered f

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLFnResolve
