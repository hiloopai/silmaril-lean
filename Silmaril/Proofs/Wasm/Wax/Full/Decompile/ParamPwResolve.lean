module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeResolve

@[expose] public section

/-! # Proofs: resolve and Core projection of the parameter-write lowered target

The proof follows `ParamOpTreeResolve.resolveToCore_tree` and reuses its lemmas read-only:
* the list-append lemmas;
* `resolve_tcode`, `bcode`, `toCore_bcode` and `detach_bcode`;
* `basePayload`.

It adds the per-write `local.set` steps:
* sugar expansion and checking;
* resolution in the parameter environment;
* hint detachment;
* the `ref.func` and label scans;
* the Core instruction projection.

No elaboration or typed lowering is involved. The statement starts from the explicit lowered
module `pwLowered`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PwResolveP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve

/-- One write's text code. -/
def setT (t : IntType) (w : Fin 2 × OpTree) : List Target.TInstr :=
  w.2.tcode t ++ [.localSet (.id (Convert.localName w.1.val))]

/-- One write's resolved code. -/
def setB (t : IntType) (w : Fin 2 × OpTree) : List Target.BInstr :=
  bcode t w.2 ++ [.localSet w.1.val]

/-- One write's Core code. -/
def setC (t : IntType) (w : Fin 2 × OpTree) : List Instr :=
  w.2.code t ++ [.localSet ⟨⟨w.1.val, by have := w.1.isLt; omega⟩⟩]

/-- The resolved body. -/
def pwBcode (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) : List Target.BInstr :=
  ws.flatMap (setB t) ++ bcode t e

/-- The Core body. -/
def pwCode (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) : List Instr :=
  ws.flatMap (setC t) ++ e.code t

theorem pwTcode_eq (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    pwTcode t ws e = ws.flatMap (setT t) ++ e.tcode t := rfl

theorem sugar_set (t : IntType) (w : Fin 2 × OpTree) :
    SugarExpand.instrs (setT t w) = setT t w := by
  simp only [setT, sugar_instrs_append, sugar_tcode]; rfl

theorem sugar_sets (t : IntType) : ∀ ws : List (Fin 2 × OpTree),
    SugarExpand.instrs (ws.flatMap (setT t)) = ws.flatMap (setT t)
  | [] => rfl
  | w :: ws => by
    simp only [List.flatMap_cons, sugar_instrs_append, sugar_set, sugar_sets t ws]

theorem check_set (t : IntType) (w : Fin 2 × OpTree) :
    SugarExpand.checkInstrs (setT t w) = .ok () := by
  simp only [setT, check_append, check_tcode]; rfl

theorem check_sets (t : IntType) : ∀ ws : List (Fin 2 × OpTree),
    SugarExpand.checkInstrs (ws.flatMap (setT t)) = .ok ()
  | [] => rfl
  | w :: ws => by
    simp only [List.flatMap_cons, check_append, check_set, check_sets t ws]; rfl

theorem resolve_set (t : IntType) (env : Resolve.Env)
    (hl : env.locals = #[some "x_0", some "x_1"]) (w : Fin 2 × OpTree) (st : Resolve.TypeUses) :
    (Resolve.instrs env [] (setT t w)).run st = .ok (setB t w, st) := by
  have ha := resolve_tcode t env hl w.2 st
  have hs : (Resolve.instrs env [] [Target.Instr.localSet (.id (Convert.localName w.1.val))]).run st
      = .ok ([.localSet w.1.val], st) := by
    obtain ⟨⟨k, hk⟩, a⟩ := w
    match k, hk with
    | 0, _ => simp only [localName_zero, Resolve.instrs, Resolve.instr, Resolve.plain, hl]; rfl
    | 1, _ => simp only [localName_one, Resolve.instrs, Resolve.instr, Resolve.plain, hl]; rfl
  simp only [setT, setB, resolve_append, StateT.run_bind, ha]
  simp only [bind, Except.bind, pure, Except.pure, StateT.pure, StateT.run] at hs ⊢
  rw [hs]

theorem resolve_sets (t : IntType) (env : Resolve.Env)
    (hl : env.locals = #[some "x_0", some "x_1"]) : ∀ (ws : List (Fin 2 × OpTree))
    (st : Resolve.TypeUses),
    (Resolve.instrs env [] (ws.flatMap (setT t))).run st = .ok (ws.flatMap (setB t), st)
  | [], st => rfl
  | w :: ws, st => by
    have hr := resolve_sets t env hl ws st
    simp only [List.flatMap_cons, resolve_append, StateT.run_bind, resolve_set t env hl w st]
    simp only [bind, Except.bind, pure, Except.pure, StateT.pure, StateT.run] at hr ⊢
    rw [hr]

theorem resolve_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) (env : Resolve.Env)
    (hl : env.locals = #[some "x_0", some "x_1"]) :
    Resolve.instrs env [] (pwTcode t ws e) = pure (pwBcode t ws e) := by
  funext st
  have h1 := resolve_sets t env hl ws st
  have h2 := resolve_tcode t env hl e st
  rw [pwTcode_eq, resolve_append]
  simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, StateT.run]
    at h1 h2 ⊢
  rw [h1]
  simp only [h2]
  rfl

theorem detach_setB (t : IntType) (w : Fin 2 × OpTree) (n : Nat) :
    Target.detachList (setB t w) n = (setB t w, n + (setB t w).length, []) := by
  simp only [setB, detach_append, detach_bcode]
  simp [Target.detachList, Target.detachInstr]
  omega

theorem detach_sets (t : IntType) : ∀ (ws : List (Fin 2 × OpTree)) (n : Nat),
    Target.detachList (ws.flatMap (setB t)) n =
      (ws.flatMap (setB t), n + (ws.flatMap (setB t)).length, [])
  | [], n => by simp [Target.detachList]
  | w :: ws, n => by
    simp only [List.flatMap_cons, detach_append, detach_setB, detach_sets t ws]
    simp
    omega

theorem detachHints_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    Target.detachHints (pwBcode t ws e) = (pwBcode t ws e, []) := by
  simp [Target.detachHints, pwBcode, detach_append, detach_sets, detach_bcode]

theorem mem_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    ∀ i ∈ pwTcode t ws e,
      (∃ x, i = .localGet x) ∨ (∃ op, i = .binOp op) ∨ (∃ x, i = .localSet x) := by
  intro i hi
  simp only [pwTcode, List.mem_append, List.mem_flatMap, List.mem_singleton] at hi
  rcases hi with ⟨w, _, hw | hw⟩ | hi
  · rcases mem_tcode t w.2 i hw with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨_, hw⟩)
  · rcases mem_tcode t e i hi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem preorder_set (t : IntType) (w : Fin 2 × OpTree) :
    Target.preorderList (setT t w) = setT t w := by
  simp only [setT, preorder_append, preorder_tcode]; rfl

theorem preorder_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    Target.preorderList (pwTcode t ws e) = pwTcode t ws e := by
  rw [pwTcode_eq, preorder_append, preorder_tcode]
  congr 1
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.flatMap_cons, preorder_append, preorder_set, ih]

theorem filterMap_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) {β : Type}
    (f : Target.TInstr → Option β) (h1 : ∀ x, f (.localGet x) = none)
    (h2 : ∀ op, f (.binOp op) = none) (h3 : ∀ x, f (.localSet x) = none) :
    (pwTcode t ws e).filterMap f = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  rcases mem_pw t ws e i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨x, rfl⟩
  · exact h1 x
  · exact h2 op
  · exact h3 x

theorem labelNames_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    Resolve.labelNames (pwTcode t ws e) = [] := by
  unfold Resolve.labelNames
  rw [preorder_pw, filterMap_pw t ws e _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]; rfl

theorem refFuncs_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    Resolve.refFuncs (pwTcode t ws e) = [] := by
  unfold Resolve.refFuncs
  rw [preorder_pw, filterMap_pw t ws e _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]

theorem toCore_setB (t : IntType) (w : Fin 2 × OpTree) :
    Bridge.toCoreInstrs (setB t w) = .ok (setC t w) := by
  obtain ⟨⟨k, hk⟩, a⟩ := w
  simp only [setB, setC, toCore_append, toCore_bcode]
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl

theorem toCore_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    Bridge.toCoreInstrs (pwBcode t ws e) = .ok (pwCode t ws e) := by
  have hs : ∀ ws : List (Fin 2 × OpTree),
      Bridge.toCoreInstrs (ws.flatMap (setB t)) = .ok (ws.flatMap (setC t)) := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.flatMap_cons, toCore_append, toCore_setB, ih]; rfl
  simp only [pwBcode, pwCode, toCore_append, hs, toCore_bcode]; rfl

theorem expandChecked_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    SugarExpand.expandChecked (pwLowered t ws e) = .ok (pwLowered t ws e) := by
  have hc : SugarExpand.checkInstrs (pwTcode t ws e) = .ok () := by
    rw [pwTcode_eq, check_append, check_sets, check_tcode]; rfl
  have hsu : SugarExpand.instrs (pwTcode t ws e) = pwTcode t ws e := by
    rw [pwTcode_eq, sugar_instrs_append, sugar_sets, sugar_tcode]
  simp only [SugarExpand.expandChecked, SugarExpand.check, pwLowered,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, hc]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons, List.map_nil,
    SugarExpand.field, hsu]

/-- The resolver payload of `pwLowered t ws e`. -/
def pwPayload (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) : Target.Module :=
  { basePayload t with code := [{ locals := [], body := pwBcode t ws e }] }

theorem module_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    (Resolve.module_ {} (pwLowered t ws e)).map (·.payload) = .ok (pwPayload t ws e) := by
  have hprep : Resolve.prepared {} (pwLowered t ws e) = pwLowered t ws e := by
    simp only [Resolve.prepared, ↓reduceIte, Resolve.declareRefs, pwLowered]
    simp [refFuncs_pw, Resolve.fieldImports]
  unfold Resolve.module_
  simp only [expandChecked_pw, hprep, bind, Except.bind]
  simp only [pwLowered, List.filterMap, List.zipIdx, List.forIn_cons, List.forIn_nil,
    localName_zero, localName_one, labelNames_pw, List.replicate_zero, List.map_cons,
    List.map_nil, List.nil_append, List.append_nil]
  simp only [resolve_pw t ws e]
  simp only [stateT_bind_pure, detachHints_pw]
  cases t <;> with_unfolding_all rfl

theorem bridge_pw (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    ∃ l, Bridge.toCoreModule (pwPayload t ws e) = .ok (treeMod t (pwCode t ws e), l) := by
  have hf : (pwPayload t ws e).functions = [0] := by cases t <;> with_unfolding_all rfl
  have hc : (pwPayload t ws e).code = [{ locals := [], body := pwBcode t ws e }] := rfl
  unfold Bridge.toCoreModule
  rw [hf, hc]
  simp only [Bridge.toCoreFuncs, toCore_pw]
  cases t <;> exact ⟨_, by with_unfolding_all rfl⟩

theorem code_toX (t : IntType) : ∀ a : OpTree, (a.toX t).code = a.code t
  | .param k => by
    obtain ⟨k, hk⟩ := k
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  | .bin o a b => by simp only [OpTree.toX, XTree.code, code_toX t a, code_toX t b, OpTree.code]

theorem pwMod_eq (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    pwMod t ws e = treeMod t (pwCode t ws e) := by
  have hcode : (pwFn t ws e).toB.code = pwCode t ws e := by
    simp only [XFnL.toB, pwFn, pwCode, List.flatMap_map, code_toX]
    congr 1
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.flatMap_cons, ih]
      obtain ⟨⟨k, hk⟩, a⟩ := w
      match k, hk with
      | 0, _ => simp only [xsetCode, setC, code_toX]; rfl
      | 1, _ => simp only [xsetCode, setC, code_toX]; rfl
  unfold pwMod xtreesModL
  simp only [bfnMod, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, hcode]
  cases t <;> rfl

theorem resolveToCore_pwLowered (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    resolveToCore (pwLowered t ws e) = .ok (pwMod t ws e) := by
  have hm := module_pw t ws e
  obtain ⟨l, hb⟩ := bridge_pw t ws e
  rw [pwMod_eq]
  unfold resolveToCore
  cases h : Resolve.module_ {} (pwLowered t ws e) with
  | error err => rw [h] at hm; cases hm
  | ok o =>
    rw [h] at hm
    have hp : o.payload = pwPayload t ws e := by simpa [Except.map] using hm
    simp only [bind, Except.bind, hp, hb]
    rfl

theorem pwLowered_nil (t : IntType) (e : OpTree) : pwLowered t [] e = treeLowered t e := by
  simp [pwLowered, pwTcode, treeLowered]

theorem ast_pw_nil (t : IntType) (e : OpTree) :
    xtreesAstL [("run", pwFn t [] e)] = treeAst t e := by
  rw [ast_pw, treeAst_eq_boundModuleAst]; rfl

theorem lowerPw_nil_iff (t : IntType) (e : OpTree) :
    Task.lowerPw t [] e ↔ Task.lowerTree t e := by
  unfold Task.lowerPw Task.lowerTree
  rw [ast_pw_nil, pwLowered_nil]

theorem pipeline_pw_of (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hL : Task.lowerPw t ws e) : RoundTrip.pipeline (pwMod t ws e) = .ok (pwMod t ws e) := by
  obtain ⟨p, hp, hsame⟩ := roundTrip_sourcePrefix_pw t ws e
  unfold RoundTrip.pipeline
  rw [hp]
  show RoundTrip.compileCore p = _
  rw [compileCore_eq, hL p hsame]
  exact resolveToCore_pwLowered t ws e

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PwResolveP
