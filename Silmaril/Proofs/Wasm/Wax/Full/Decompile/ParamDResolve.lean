module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DResolve.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwResolve
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Names.Alloc
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Thms

@[expose] public section

/-! # Proofs: resolve and Core projection of the declared-local lowered target

The proof follows `ParamPwResolve.resolveToCore_pwLowered` and reuses its lemmas and
`ParamOpTreeResolve`'s read-only: the list-append lemmas, `bcode`, `toCore_bcode`,
`detach_bcode`, `code_toX`, `basePayload` and `stateT_bind_pure`. It adds:

* **The local name space.** `localName_inj` (from `Names.Alloc.toString_injective`) and
  `resolve_dSpace`: production `Space.resolve` finds `x_k` at index `k` in `dSpace n` for every
  `k < n`. It requires the name to occur exactly once, which holds because the names are
  distinct.
* **Tree resolution in any local space** (`resolve_tcode_of`). Its only hypotheses are that
  `x_0` and `x_1` resolve to `0` and `1`. `ParamOpTreeResolve.resolve_tcode` fixes the space to
  the two parameters, which no longer holds once there are declared locals.
* **The declared locals.** The resolver's local space is the parameter names followed by
  `dLocals`' names, which is `dSpace (2 + nl)` (`lsp_d`). Each declared local's type resolves to
  `bval t` (`mapM_valType`), and projects to the Core type `num (int t)` (`mapRes_replicate`).
* **The module payload with a symbolic number of locals** (`module_d`). The locals list, its name
  space and the body are abstracted before the kernel evaluates the rest of the module. Its
  hypotheses are discharged by `module_dLowered`.
* **Index bounds.** Every written or read index is below `2 + nl < 2 ^ 32` (`DFn.bounded`), so the
  Core index exists and equals `Convert.idx` (`idx_of_lt`, `toCore_local`).

No elaboration or typed lowering is involved: the statement starts from the explicit lowered
module `dLowered`. `pipeline_d_of` composes it with the declared-local source prefix, conditional
on `Task.lowerD`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DResolveP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PwResolveP

/-! ## The local name space -/

theorem localName_inj {a b : Nat} (h : Convert.localName a = Convert.localName b) : a = b := by
  apply Silmaril.Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.toString_injective
  have h' := congrArg String.toList h
  simp only [Convert.localName, String.toList_append] at h'
  exact String.toList_inj.mp (List.append_cancel_left h')

theorem zipIdx_dSpace (n : Nat) :
    (dSpace n).zipIdx = (List.range n).map fun j => (some (Convert.localName j), j) := by
  apply List.ext_getElem <;> simp [dSpace]

theorem resolve_dSpace {n k : Nat} (hk : k < n) :
    Resolve.Space.resolve (dSpace n).toArray "local" (.id (Convert.localName k)) = .ok k := by
  unfold Resolve.Space.resolve
  have : ((dSpace n).toArray.toList.zipIdx.filter (·.1 == some (Convert.localName k))).map (·.2)
      = [k] := by
    rw [List.toList_toArray, zipIdx_dSpace, List.filter_map, List.map_map]
    have hf : List.filter ((fun x => x.1 == some (Convert.localName k)) ∘
        fun j => (some (Convert.localName j), j)) (List.range n) = [k] := by
      have hp : ((fun x => x.1 == some (Convert.localName k)) ∘
          fun j => (some (Convert.localName j), j)) = fun j => decide (j = k) := by
        funext j
        by_cases h : j = k
        · subst h; simp
        · have : Convert.localName j ≠ Convert.localName k := fun e => h (localName_inj e)
          simp [h, this]
      rw [hp, List.filter_eq, List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hk)]
      rfl
    rw [hf]; rfl
  dsimp only
  rw [this]; rfl

/-! ## The body -/

/-- The resolved body. -/
def dBcode (f : DFn) : List Target.BInstr :=
  f.ws.flatMap (fun w => bcode f.t w.2 ++ [.localSet w.1.val]) ++ [.localGet f.r.val]

/-- The resolver payload of `dLowered f`. -/
def dPayload (f : DFn) : Target.Module :=
  { basePayload f.t with code := [{ locals := List.replicate f.nl (bval f.t), body := dBcode f }] }

theorem lsp_d (f : DFn) :
    [some (Convert.localName 0), some (Convert.localName 1)] ++ (dLocals f).map (·.1) =
      dSpace (2 + f.nl) := by
  rw [dSpace, List.range_add, List.map_append, List.map_map, dLocals, List.map_map]
  rfl

theorem mapM_valType (env : Resolve.Env) (t : IntType) :
    ∀ l : List (Option String × Target.TValType), (∀ p ∈ l, p.2 = tval t) →
      l.mapM (fun p => Resolve.valType env p.2) = .ok (List.replicate l.length (bval t))
  | [], _ => rfl
  | p :: l, h => by
    have hp : p.2 = tval t := h p (by simp)
    have ih := mapM_valType env t l (fun q hq => h q (by simp [hq]))
    rw [List.mapM_cons, hp, ih]
    cases t <;> rfl


/-- One write's text, resolved and Core code. -/
def wT (t : IntType) {n : Nat} (w : Fin n × OpTree) : List Target.TInstr :=
  w.2.tcode t ++ [.localSet (.id (Convert.localName w.1.val))]
def wB (t : IntType) {n : Nat} (w : Fin n × OpTree) : List Target.BInstr :=
  bcode t w.2 ++ [.localSet w.1.val]
def wC (t : IntType) {n : Nat} (w : Fin n × OpTree) : List Instr :=
  w.2.code t ++ [.localSet ⟨Convert.idx w.1.val⟩]

/-- The Core body. -/
def dCode (f : DFn) : List Instr :=
  f.ws.flatMap (wC f.t) ++ [.localGet ⟨Convert.idx f.r.val⟩]

/-- The Core module: `treeMod`'s type and export, and one function with `nl` locals of type `t`.
-/
def dCore (f : DFn) : Module :=
  { treeMod f.t (dCode f) with
    funcs := [Func.mk ⟨⟨0, by decide⟩⟩ (List.replicate f.nl (.num (.int f.t))) (dCode f)] }

theorem dTcode_eq (f : DFn) :
    dTcode f = f.ws.flatMap (wT f.t) ++ [.localGet (.id (Convert.localName f.r.val))] := rfl
theorem dBcode_eq (f : DFn) :
    dBcode f = f.ws.flatMap (wB f.t) ++ [.localGet f.r.val] := rfl

theorem resolve_tcode_of (t : IntType) (env : Resolve.Env)
    (h0 : env.locals.resolve "local" (.id (Convert.localName 0)) = .ok 0)
    (h1 : env.locals.resolve "local" (.id (Convert.localName 1)) = .ok 1) :
    ∀ (e : OpTree) (st : Resolve.TypeUses),
      (Resolve.instrs env [] (e.tcode t)).run st = .ok (bcode t e, st)
  | .param k, st => by
    obtain ⟨k, hk⟩ := k
    match k, hk with
    | 0, _ =>
      simp only [OpTree.tcode, bcode, Resolve.instrs, Resolve.instr, Resolve.plain, h0]
      rfl
    | 1, _ =>
      simp only [OpTree.tcode, bcode, Resolve.instrs, Resolve.instr, Resolve.plain, h1]
      rfl
  | .bin o a b, st => by
    have hb : Resolve.instrs env [] (OpTree.tcode t b) st = .ok (bcode t b, st) :=
      resolve_tcode_of t env h0 h1 b st
    have hop : Resolve.instrs env [] [Target.Instr.binOp (tnum t o)] st =
        .ok ([.binOp (tnum t o)], st) := rfl
    simp only [OpTree.tcode, resolve_append, StateT.run_bind, resolve_tcode_of t env h0 h1 a st]
    simp only [bind, Except.bind, pure, Except.pure, StateT.pure, StateT.run, hb, hop, bcode,
      List.append_assoc]

theorem resolve_local1 (env : Resolve.Env) (k : Nat)
    (h : env.locals.resolve "local" (.id (Convert.localName k)) = .ok k) (st : Resolve.TypeUses) :
    (Resolve.instrs env [] [Target.Instr.localSet (.id (Convert.localName k))]).run st =
        .ok ([.localSet k], st) ∧
    (Resolve.instrs env [] [Target.Instr.localGet (.id (Convert.localName k))]).run st =
        .ok ([.localGet k], st) := by
  constructor <;> (simp only [Resolve.instrs, Resolve.instr, Resolve.plain, h]; rfl)

theorem resolve_d (f : DFn) (env : Resolve.Env)
    (hl : env.locals = (dSpace (2 + f.nl)).toArray) :
    Resolve.instrs env [] (dTcode f) = pure (dBcode f) := by
  have hk : ∀ k, k < 2 + f.nl →
      env.locals.resolve "local" (.id (Convert.localName k)) = .ok k :=
    fun k hk => hl ▸ resolve_dSpace hk
  have hw : ∀ (ws : List (Fin (2 + f.nl) × OpTree)) (st : Resolve.TypeUses),
      (Resolve.instrs env [] (ws.flatMap (wT f.t))).run st = .ok (ws.flatMap (wB f.t), st) := by
    intro ws
    induction ws with
    | nil => intro st; rfl
    | cons w ws ih =>
      intro st
      have ha := resolve_tcode_of f.t env (hk 0 (by omega)) (hk 1 (by omega)) w.2 st
      have hs := (resolve_local1 env w.1.val (hk _ w.1.isLt) st).1
      have hr := ih st
      simp only [List.flatMap_cons, wT, wB, resolve_append, StateT.run_bind, ha]
      simp only [bind, Except.bind, pure, Except.pure, StateT.pure, StateT.run] at hs hr ⊢
      rw [hs]; dsimp only; rw [hr]
  funext st
  have h1 := hw f.ws st
  have h2 := (resolve_local1 env f.r.val (hk _ f.r.isLt) st).2
  rw [dTcode_eq, resolve_append]
  simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, StateT.run]
    at h1 h2 ⊢
  rw [h1]
  simp only [h2]
  rfl

theorem mem_d (f : DFn) : ∀ i ∈ dTcode f,
    (∃ x, i = .localGet x) ∨ (∃ op, i = .binOp op) ∨ (∃ x, i = .localSet x) := by
  intro i hi
  simp only [dTcode, List.mem_append, List.mem_flatMap, List.mem_singleton] at hi
  rcases hi with ⟨w, _, hw | hw⟩ | hi
  · rcases mem_tcode f.t w.2 i hw with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨_, hw⟩)
  · exact Or.inl ⟨_, hi⟩

theorem filterMap_d (f : DFn) {β : Type}
    (g : Target.TInstr → Option β) (h1 : ∀ x, g (.localGet x) = none)
    (h2 : ∀ op, g (.binOp op) = none) (h3 : ∀ x, g (.localSet x) = none) :
    (dTcode f).filterMap g = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  rcases mem_d f i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨x, rfl⟩
  · exact h1 x
  · exact h2 op
  · exact h3 x

theorem preorder_d (f : DFn) : Target.preorderList (dTcode f) = dTcode f := by
  rw [dTcode_eq, preorder_append]
  congr 1
  induction f.ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, preorder_append, ih, wT, preorder_tcode]; rfl

theorem labelNames_d (f : DFn) : Resolve.labelNames (dTcode f) = [] := by
  unfold Resolve.labelNames
  rw [preorder_d, filterMap_d f _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]; rfl

theorem refFuncs_d (f : DFn) : Resolve.refFuncs (dTcode f) = [] := by
  unfold Resolve.refFuncs
  rw [preorder_d, filterMap_d f _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]

theorem detachHints_d (f : DFn) : Target.detachHints (dBcode f) = (dBcode f, []) := by
  have hs : ∀ (ws : List (Fin (2 + f.nl) × OpTree)) (n : Nat),
      Target.detachList (ws.flatMap (wB f.t)) n =
        (ws.flatMap (wB f.t), n + (ws.flatMap (wB f.t)).length, []) := by
    intro ws
    induction ws with
    | nil => intro n; simp [Target.detachList]
    | cons w ws ih =>
      intro n
      simp only [List.flatMap_cons, wB, detach_append, detach_bcode, ih]
      simp [Target.detachList, Target.detachInstr]
      omega
  simp [Target.detachHints, dBcode_eq, detach_append, hs, Target.detachList, Target.detachInstr]

theorem expandChecked_d (f : DFn) :
    SugarExpand.expandChecked (dLowered f) = .ok (dLowered f) := by
  have hsw : ∀ ws : List (Fin (2 + f.nl) × OpTree),
      SugarExpand.instrs (ws.flatMap (wT f.t)) = ws.flatMap (wT f.t) ∧
      SugarExpand.checkInstrs (ws.flatMap (wT f.t)) = .ok () := by
    intro ws
    induction ws with
    | nil => exact ⟨rfl, rfl⟩
    | cons w ws ih =>
      simp only [List.flatMap_cons, wT, sugar_instrs_append, check_append, sugar_tcode,
        check_tcode, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  have hc : SugarExpand.checkInstrs (dTcode f) = .ok () := by
    rw [dTcode_eq, check_append, (hsw _).2]; rfl
  have hsu : SugarExpand.instrs (dTcode f) = dTcode f := by
    rw [dTcode_eq, sugar_instrs_append, (hsw _).1]; rfl
  simp only [SugarExpand.expandChecked, SugarExpand.check, dLowered,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, hc]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons, List.map_nil,
    SugarExpand.field, hsu]

theorem named_d (n : Nat) :
    (Resolve.named (dSpace (2 + n)).toArray).isEmpty = false := by
  rw [dSpace, show 2 + n = (n + 1) + 1 by omega, List.range_succ_eq_map]
  simp [Resolve.named]

theorem dLocals_ty (f : DFn) : ∀ p ∈ dLocals f, p.2 = tval f.t := by
  intro p hp; simp only [dLocals, List.mem_map] at hp; obtain ⟨_, _, rfl⟩ := hp; rfl

theorem dLocals_length (f : DFn) : (dLocals f).length = f.nl := by simp [dLocals]

theorem module_d (f : DFn)
    (hres : ∀ env : Resolve.Env,
      env.locals = (dSpace (2 + f.nl)).toArray →
      Resolve.instrs env [] (dTcode f) = pure (dBcode f))
    (hex : SugarExpand.expandChecked (dLowered f) = .ok (dLowered f))
    (hrf : Resolve.refFuncs (dTcode f) = [])
    (hlab : Resolve.labelNames (dTcode f) = [])
    (hdet : Target.detachHints (dBcode f) = (dBcode f, [])) :
    (Resolve.module_ {} (dLowered f)).map (·.payload) = .ok (dPayload f) := by
  have hprep : Resolve.prepared {} (dLowered f) = dLowered f := by
    simp only [Resolve.prepared, ↓reduceIte, Resolve.declareRefs, dLowered]
    simp [hrf, Resolve.fieldImports]
  unfold Resolve.module_
  simp only [hex, hprep, bind, Except.bind]
  simp only [dLowered, List.filterMap, List.zipIdx, List.forIn_cons, List.forIn_nil,
    hlab, List.replicate_zero, List.map_cons,
    List.map_nil, List.nil_append]
  simp only [lsp_d, named_d, mapM_valType _ f.t (dLocals f) (dLocals_ty f), dLocals_length]
  simp only [hres]
  simp only [stateT_bind_pure, hdet]
  unfold dPayload
  generalize Resolve.named (dSpace (2 + f.nl)).toArray = N
  generalize dLocals f = L
  generalize dTcode f = T
  generalize dBcode f = B
  generalize List.replicate f.nl (bval f.t) = LS
  generalize f.t = t
  cases t <;> with_unfolding_all rfl


theorem module_dLowered (f : DFn) :
    (Resolve.module_ {} (dLowered f)).map (·.payload) = .ok (dPayload f) :=
  module_d f (resolve_d f) (expandChecked_d f) (refFuncs_d f) (labelNames_d f) (detachHints_d f)

theorem idx_of_lt {k : Nat} (hk : k < 2 ^ 32) : Convert.idx k = ⟨k, hk⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hk)

theorem toCore_local {k : Nat} (hk : k < 2 ^ 32) :
    Bridge.toCoreInstrs [.localSet k] = .ok [.localSet ⟨Convert.idx k⟩] ∧
    Bridge.toCoreInstrs [.localGet k] = .ok [.localGet ⟨Convert.idx k⟩] := by
  have hk' : k < 4294967296 := hk
  rw [idx_of_lt hk]
  constructor <;>
    simp only [Bridge.toCoreInstrs, Bridge.toCoreInstr, Bridge.toCoreIdx, bind, Except.bind, hk',
      dite_true]

theorem toCore_d (f : DFn) : Bridge.toCoreInstrs (dBcode f) = .ok (dCode f) := by
  have hb : ∀ k, k < 2 + f.nl → k < 2 ^ 32 := fun k hk => by have := f.bounded; omega
  have hs : ∀ ws : List (Fin (2 + f.nl) × OpTree),
      Bridge.toCoreInstrs (ws.flatMap (wB f.t)) = .ok (ws.flatMap (wC f.t)) := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.flatMap_cons, wB, wC, toCore_append, toCore_bcode, ih,
        (toCore_local (hb _ w.1.isLt)).1]; rfl
  simp only [dBcode_eq, dCode, toCore_append, hs, (toCore_local (hb _ f.r.isLt)).2]; rfl

theorem mapRes_replicate (t : IntType) (n : Nat) :
    Bridge.mapRes Bridge.toCoreVal (List.replicate n (bval t)) =
      .ok (List.replicate n (.num (.int t))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, Bridge.mapRes, ih]
    cases t <;> rfl

theorem bridge_d (f : DFn) : ∃ l, Bridge.toCoreModule (dPayload f) = .ok (dCore f, l) := by
  have hf : (dPayload f).functions = [0] := by
    unfold dPayload; generalize f.t = t; cases t <;> with_unfolding_all rfl
  have hc : (dPayload f).code = [{ locals := List.replicate f.nl (bval f.t), body := dBcode f }] :=
    rfl
  unfold Bridge.toCoreModule
  rw [hf, hc]
  simp only [Bridge.toCoreFuncs, toCore_d, mapRes_replicate]
  unfold dPayload dCore
  generalize dCode f = C
  generalize f.nl = n
  generalize f.t = t
  cases t <;> exact ⟨_, by with_unfolding_all rfl⟩

theorem dMod_eq (f : DFn) : dMod f = dCore f := by
  have hcode : f.toX.toB.code = dCode f := by
    simp only [XFnL.toB, DFn.toX, dCode, List.flatMap_map]
    congr 1
    · congr 1
      funext w
      simp only [xsetCode, wC, code_toX]
  unfold dMod xtreesModL dCore
  simp only [bfnMod, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, hcode]
  simp only [XFnL.toB, DFn.toX, List.map_replicate]
  generalize dCode f = C
  rcases f with ⟨t, n, ws, r, hb, hr⟩
  cases t <;> rfl

theorem resolveToCore_dLowered (f : DFn) : resolveToCore (dLowered f) = .ok (dMod f) := by
  have hm := module_dLowered f
  obtain ⟨l, hb⟩ := bridge_d f
  rw [dMod_eq]
  unfold resolveToCore
  cases h : Resolve.module_ {} (dLowered f) with
  | error err => rw [h] at hm; cases hm
  | ok o =>
    rw [h] at hm
    have hp : o.payload = dPayload f := by simpa [Except.map] using hm
    simp only [bind, Except.bind, hp, hb]
    rfl

theorem pipeline_d_of (f : DFn) (hL : Task.lowerD f) :
    RoundTrip.pipeline (dMod f) = .ok (dMod f) := by
  obtain ⟨p, hp, hsame⟩ := roundTrip_sourcePrefix_d f
  unfold RoundTrip.pipeline
  rw [hp]
  show RoundTrip.compileCore p = _
  rw [compileCore_eq, hL p hsame]
  exact resolveToCore_dLowered f

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DResolveP
