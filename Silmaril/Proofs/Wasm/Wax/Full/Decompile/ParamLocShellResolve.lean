module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LocShellResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDResolve
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Defs

@[expose] public section

/-! # Proofs: resolution of structured bodies with declared locals, at any integer type

See `Silmaril.Wasm.Wax.Full.Decompile.Param.LocShellResolve.Thms` for the statements.
* The closure lemmas generalize `STreeResolve`'s (#9772) to the local space `dSpace n`. Local
  reads and writes resolve through `DResolve`'s unique lookup (`resolve_dSpace`), and a `block` or
  `if` of either integer type resolves its body under one more `none` label.
* `module_of` is `DResolve`'s `module_d` for any body with the invariant and any resolver
  options. The local space of `locShell t nl` is `dSpace (2 + nl)` (`lsp_loc`).
* `toCoreModule_of` is the Bridge on the payload, with `nl` locals of type `t`.
* The instances re-derive `DResolve.resolveToCore_dLowered` (`resolveToCore_dLowered'`) and
  `STreeResolve.resolveToCore_stLowered` (`resolveToCore_st'`) through the generic theorem, as
  checks of its generality. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DResolveP

/-! ## Closure of the body invariant -/

theorem nil (n : Nat) : ResolvesBodyL n [] [] where
  sugar := rfl
  check := rfl
  resolve := fun _ _ _ _ => rfl
  detach := fun k => ⟨k, rfl⟩
  plain := by simp [Target.preorderList]

theorem append {n : Nat} {b₁ b₂ : List Target.TInstr} {c₁ c₂ : List Target.BInstr}
    (h₁ : ResolvesBodyL n b₁ c₁) (h₂ : ResolvesBodyL n b₂ c₂) :
    ResolvesBodyL n (b₁ ++ b₂) (c₁ ++ c₂) where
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
    intro k
    obtain ⟨k₁, e₁⟩ := h₁.detach k
    obtain ⟨k₂, e₂⟩ := h₂.detach k₁
    exact ⟨k₂, by simp [detach_append, e₁, e₂]⟩
  plain := by
    intro i hi
    rw [preorder_append, List.mem_append] at hi
    rcases hi with hi | hi
    · exact h₁.plain i hi
    · exact h₂.plain i hi

theorem localGet {n k : Nat} (hk : k < n) :
    ResolvesBodyL n [.localGet (.id (Convert.localName k))] [.localGet k] where
  sugar := rfl
  check := rfl
  resolve := by
    intro env ls st hl
    simp [Resolve.instrs, Resolve.instr, Resolve.plain, hl, resolve_dSpace hk, StateT.run,
      bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, StateT.lift,
      Functor.map, Except.map, Resolve.instr.lift]
  detach := fun k => ⟨_, rfl⟩
  plain := by simp [Target.preorderList, Target.Instr.preorder, PlainNodeL]

theorem localSet {n k : Nat} (hk : k < n) :
    ResolvesBodyL n [.localSet (.id (Convert.localName k))] [.localSet k] where
  sugar := rfl
  check := rfl
  resolve := by
    intro env ls st hl
    simp [Resolve.instrs, Resolve.instr, Resolve.plain, hl, resolve_dSpace hk, StateT.run,
      bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, StateT.lift,
      Functor.map, Except.map, Resolve.instr.lift]
  detach := fun k => ⟨_, rfl⟩
  plain := by simp [Target.preorderList, Target.Instr.preorder, PlainNodeL]

theorem localTee {n k : Nat} (hk : k < n) :
    ResolvesBodyL n [.localTee (.id (Convert.localName k))] [.localTee k] where
  sugar := rfl
  check := rfl
  resolve := by
    intro env ls st hl
    simp [Resolve.instrs, Resolve.instr, Resolve.plain, hl, resolve_dSpace hk, StateT.run,
      bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, StateT.lift,
      Functor.map, Except.map, Resolve.instr.lift]
  detach := fun k => ⟨_, rfl⟩
  plain := by simp [Target.preorderList, Target.Instr.preorder, PlainNodeL]

theorem binOp (n : Nat) (t : IntType) (o : IntBinOp) :
    ResolvesBodyL n [.binOp (tnum t o)] [.binOp (tnum t o)] where
  sugar := rfl
  check := rfl
  resolve := fun _ _ _ _ => rfl
  detach := fun k => ⟨_, rfl⟩
  plain := by simp [Target.preorderList, Target.Instr.preorder, PlainNodeL]

theorem block {n : Nat} (t : IntType) {b : List Target.TInstr} {c : List Target.BInstr}
    (h : ResolvesBodyL n b c) :
    ResolvesBodyL n [.block none (some (.valType (tval t))) b]
      [.block () (some (.valType (bval t))) c] where
  sugar := by simp only [SugarExpand.instrs, SugarExpand.instr, h.sugar, List.append_nil]
  check := by simp only [SugarExpand.checkInstrs, SugarExpand.checkInstr, h.check]; rfl
  resolve := by
    intro env ls st hl
    have e := h.resolve env (none :: ls) st hl
    simp only [StateT.run] at e
    cases t <;>
    simp only [Resolve.instrs, Resolve.instr, Resolve.blockType, Resolve.normBlockType,
      tval, bval, Resolve.valType, StateT.run, bind, StateT.bind, pure, StateT.pure, StateT.lift,
      Except.bind, Except.pure, e, Resolve.valTypeFuel]
  detach := by
    intro k
    obtain ⟨k', e⟩ := h.detach (k + 1)
    exact ⟨k', by simp [Target.detachList, Target.detachInstr, e]⟩
  plain := by
    intro i hi
    simp only [Target.preorderList, Target.Instr.preorder, List.append_nil, List.mem_cons] at hi
    rcases hi with rfl | hi
    · trivial
    · exact h.plain i hi

theorem ifElse {n : Nat} (t : IntType) {th el : List Target.TInstr} {ct ce : List Target.BInstr}
    (ht : ResolvesBodyL n th ct) (he : ResolvesBodyL n el ce) :
    ResolvesBodyL n [.if none (some (.valType (tval t))) th el]
      [.if () (some (.valType (bval t))) ct ce] where
  sugar := by
    simp only [SugarExpand.instrs, SugarExpand.instr, ht.sugar, he.sugar, List.append_nil]
  check := by
    simp only [SugarExpand.checkInstrs, SugarExpand.checkInstr, ht.check, he.check]; rfl
  resolve := by
    intro env ls st hl
    have et := ht.resolve env (none :: ls) st hl
    have ee := he.resolve env (none :: ls) st hl
    simp only [StateT.run] at et ee
    cases t <;>
    simp only [Resolve.instrs, Resolve.instr, Resolve.blockType, Resolve.normBlockType,
      tval, bval, Resolve.valType, StateT.run, bind, StateT.bind, pure, StateT.pure, StateT.lift,
      Except.bind, Except.pure, et, ee, Resolve.valTypeFuel]
  detach := by
    intro k
    obtain ⟨k', et⟩ := ht.detach (k + 1)
    obtain ⟨k'', ee⟩ := he.detach k'
    exact ⟨k'', by simp [Target.detachList, Target.detachInstr, et, ee]⟩
  plain := by
    intro i hi
    simp only [Target.preorderList, Target.Instr.preorder, List.append_nil,
      List.mem_cons, List.mem_append] at hi
    rcases hi with rfl | hi | hi
    · trivial
    · exact ht.plain i hi
    · exact he.plain i hi

/-! ## The module -/

theorem labelNames_of {n : Nat} {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBodyL n body bb) : Resolve.labelNames body = [] := by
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
    cases i <;> simp_all [PlainNodeL] <;> split at hp <;> simp_all
  obtain ⟨l, k⟩ := p
  have := hnone l (List.fst_mem_of_mem_zipIdx hp)
  simp [this]

theorem refFuncs_of {n : Nat} {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBodyL n body bb) : Resolve.refFuncs body = [] := by
  unfold Resolve.refFuncs
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  have hp := h.plain i hi
  cases i <;> simp_all [PlainNodeL]

theorem detachHints_of {n : Nat} {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBodyL n body bb) : Target.detachHints bb = (bb, []) := by
  obtain ⟨k, hk⟩ := h.detach 0
  simp [Target.detachHints, hk]

theorem expandChecked_of {t : IntType} {nl : Nat} {body : List Target.TInstr}
    {bb : List Target.BInstr} (h : ResolvesBodyL (2 + nl) body bb) :
    SugarExpand.expandChecked (locShell t nl body) = .ok (locShell t nl body) := by
  simp only [SugarExpand.expandChecked, SugarExpand.check, locShell,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, h.check]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons, List.map_nil,
    SugarExpand.field, h.sugar]

theorem prepared_of (o : Resolve.Options) {t : IntType} {nl : Nat} {body : List Target.TInstr}
    {bb : List Target.BInstr} (h : ResolvesBodyL (2 + nl) body bb) :
    Resolve.prepared o (locShell t nl body) = locShell t nl body := by
  unfold Resolve.prepared
  split
  · simp only [Resolve.declareRefs, locShell]
    simp [refFuncs_of h, Resolve.fieldImports]
  · rfl

theorem lsp_loc (t : IntType) (nl : Nat) :
    [some (Convert.localName 0), some (Convert.localName 1)] ++ (locLocals t nl).map (·.1) =
      dSpace (2 + nl) := by
  rw [dSpace, List.range_add, List.map_append, List.map_map, locLocals, List.map_map]
  rfl

theorem locLocals_ty (t : IntType) (nl : Nat) : ∀ p ∈ locLocals t nl, p.2 = tval t := by
  intro p hp; simp only [locLocals, List.mem_map] at hp; obtain ⟨_, _, rfl⟩ := hp; rfl

theorem locLocals_length (t : IntType) (nl : Nat) : (locLocals t nl).length = nl := by
  simp [locLocals]

theorem resolve_pure_of {n : Nat} {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBodyL n body bb) (env : Resolve.Env) (hl : env.locals = (dSpace n).toArray) :
    Resolve.instrs env [] body = pure bb := by
  funext st
  exact h.resolve env [] st hl

/-- **Production resolution** of the shell around a body with the invariant: the payload. -/
theorem module_of (o : Resolve.Options) (t : IntType) (nl : Nat) {body : List Target.TInstr}
    {bb : List Target.BInstr} (h : ResolvesBodyL (2 + nl) body bb) :
    (Resolve.module_ o (locShell t nl body)).map (·.payload) = .ok (locPayload t nl bb) := by
  unfold Resolve.module_
  simp only [expandChecked_of h, prepared_of o h, bind, Except.bind]
  simp only [locShell, List.filterMap, List.zipIdx, List.forIn_cons, List.forIn_nil,
    labelNames_of h, List.replicate_zero, List.map_cons, List.map_nil, List.nil_append]
  simp only [lsp_loc, named_d, mapM_valType _ t (locLocals t nl) (locLocals_ty t nl),
    locLocals_length]
  simp only [resolve_pure_of h]
  simp only [stateT_bind_pure, detachHints_of h]
  unfold locPayload
  generalize Resolve.named (dSpace (2 + nl)).toArray = N
  generalize locLocals t nl = L
  generalize body = T
  generalize bb = B
  generalize List.replicate nl (bval t) = LS
  cases t <;> with_unfolding_all rfl

/-! ## Core projection -/

theorem toCore_localGet {k : Nat} (hk : k < 2 ^ 32) :
    Bridge.toCoreInstrs [.localGet k] = .ok [.localGet ⟨Convert.idx k⟩] :=
  (toCore_local hk).2

theorem toCore_localSet {k : Nat} (hk : k < 2 ^ 32) :
    Bridge.toCoreInstrs [.localSet k] = .ok [.localSet ⟨Convert.idx k⟩] :=
  (toCore_local hk).1

theorem toCore_localTee {k : Nat} (hk : k < 2 ^ 32) :
    Bridge.toCoreInstrs [.localTee k] = .ok [.localTee ⟨Convert.idx k⟩] := by
  have hk' : k < 4294967296 := hk
  rw [idx_of_lt hk]
  simp only [Bridge.toCoreInstrs, Bridge.toCoreInstr, Bridge.toCoreIdx, bind, Except.bind, hk',
    dite_true]

theorem toCore_binOp (t : IntType) (o : IntBinOp) :
    Bridge.toCoreInstrs [.binOp (tnum t o)] = .ok [.intBinOp t o] := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> rfl

theorem toCore_block (t : IntType) {c : List Target.BInstr} {code : List Instr}
    (h : Bridge.toCoreInstrs c = .ok code) :
    Bridge.toCoreInstrs [.block () (some (.valType (bval t))) c] =
      .ok [.block (.value (.num (.int t))) code] := by
  cases t <;>
  simp [bval, Bridge.toCoreInstrs, Bridge.toCoreInstr, Bridge.toCoreBlockType, Bridge.toCoreVal, h,
    bind, Except.bind]

theorem toCore_if (t : IntType) {ct ce : List Target.BInstr} {codet codee : List Instr}
    (ht : Bridge.toCoreInstrs ct = .ok codet) (he : Bridge.toCoreInstrs ce = .ok codee) :
    Bridge.toCoreInstrs [.if () (some (.valType (bval t))) ct ce] =
      .ok [.if_ (.value (.num (.int t))) codet codee] := by
  cases t <;>
  simp [bval, Bridge.toCoreInstrs, Bridge.toCoreInstr, Bridge.toCoreBlockType, Bridge.toCoreVal, ht,
    he, bind, Except.bind]

theorem toCore_app {c₁ c₂ : List Target.BInstr} {k₁ k₂ : List Instr}
    (h₁ : Bridge.toCoreInstrs c₁ = .ok k₁) (h₂ : Bridge.toCoreInstrs c₂ = .ok k₂) :
    Bridge.toCoreInstrs (c₁ ++ c₂) = .ok (k₁ ++ k₂) := by
  rw [toCore_append, h₁, h₂]; rfl

/-- **Core projection** of the payload. -/
theorem toCoreModule_of (t : IntType) (nl : Nat) {bb : List Target.BInstr} {code : List Instr}
    (h : Bridge.toCoreInstrs bb = .ok code) :
    Bridge.toCoreModule (locPayload t nl bb) = .ok (locMod t nl code, {}) := by
  have hf : (locPayload t nl bb).functions = [0] := rfl
  have hc : (locPayload t nl bb).code = [{ locals := List.replicate nl (bval t), body := bb }] :=
    rfl
  unfold Bridge.toCoreModule
  rw [hf, hc]
  simp only [Bridge.toCoreFuncs, h, mapRes_replicate]
  unfold locPayload locMod
  generalize code = C
  generalize nl = n
  cases t <;> with_unfolding_all rfl

theorem resolveToCore_of (t : IntType) (nl : Nat) {body : List Target.TInstr}
    {bb : List Target.BInstr} {code : List Instr} (h : ResolvesBodyL (2 + nl) body bb)
    (hc : Bridge.toCoreInstrs bb = .ok code) :
    resolveToCore (locShell t nl body) = .ok (locMod t nl code) := by
  have hm := module_of {} t nl h
  unfold resolveToCore
  cases hr : Resolve.module_ {} (locShell t nl body) with
  | error err => rw [hr] at hm; cases hm
  | ok r =>
    rw [hr] at hm
    have hp : r.payload = locPayload t nl bb := by simpa [Except.map] using hm
    simp only [bind, Except.bind, hp, toCoreModule_of t nl hc]
    rfl

/-! ## Instance: the declared-local model `DFn` -/

theorem resolves_tcode (t : IntType) {n : Nat} (hn : 2 ≤ n) :
    ∀ e : OpTree, ResolvesBodyL n (e.tcode t) (bcode t e)
  | .param k => localGet (by omega)
  | .bin o a b => append (append (resolves_tcode t hn a) (resolves_tcode t hn b)) (binOp n t o)

theorem resolves_d (f : DFn) : ResolvesBodyL (2 + f.nl) (dTcode f) (dBcode f) := by
  have hs : ∀ ws : List (Fin (2 + f.nl) × OpTree),
      ResolvesBodyL (2 + f.nl) (ws.flatMap (wT f.t)) (ws.flatMap (wB f.t)) := by
    intro ws
    induction ws with
    | nil => exact nil _
    | cons w ws ih =>
      simp only [List.flatMap_cons]
      exact append (append (resolves_tcode f.t (by omega) w.2) (localSet w.1.isLt)) ih
  rw [dTcode_eq, dBcode_eq]
  exact append (hs f.ws) (localGet f.r.isLt)

theorem dLowered_eq (f : DFn) : dLowered f = locShell f.t f.nl (dTcode f) := rfl

theorem resolveToCore_dLowered' (f : DFn) : resolveToCore (dLowered f) = .ok (dMod f) := by
  rw [dLowered_eq, resolveToCore_of f.t f.nl (resolves_d f) (toCore_d f), dMod_eq]
  rfl

/-! ## Instance: the nested structured model `STree` (`t = .i32`, `nl = 0`) -/

open Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter in
theorem resolves_st : ∀ e : STree, ResolvesBodyL 2 (stTcode e) (stBcode e)
  | .local k => localGet k.isLt
  | .bin o a b => append (append (resolves_st a) (resolves_st b)) (binOp 2 .i32 o)
  | .blk e => block .i32 (resolves_st e)
  | .ite c a b => append (resolves_st c) (ifElse .i32 (resolves_st a) (resolves_st b))

open Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter in
theorem core_st : ∀ e : STree, Bridge.toCoreInstrs (stBcode e) = .ok (stCode e)
  | .local k => toCore_localGet (by have := k.isLt; omega)
  | .bin o a b => toCore_app (toCore_app (core_st a) (core_st b)) (toCore_binOp .i32 o)
  | .blk e => toCore_block .i32 (core_st e)
  | .ite c a b => toCore_app (core_st c) (toCore_if .i32 (core_st a) (core_st b))

theorem stShell_eq (e : STree) : locShell .i32 0 (stTcode e) = oneFuncLowered .i32 (stTcode e) :=
  rfl

theorem stMod_eq (code : List Instr) : locMod .i32 0 code = treeMod .i32 code := rfl

theorem resolveToCore_st' (e : STree) :
    resolveToCore (oneFuncLowered .i32 (stTcode e)) = .ok (treeMod .i32 (stCode e)) := by
  rw [← stShell_eq, resolveToCore_of .i32 0 (resolves_st e) (core_st e), stMod_eq]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP
