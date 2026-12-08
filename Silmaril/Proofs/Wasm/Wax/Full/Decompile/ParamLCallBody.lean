module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBody.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerCall.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerFunc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DDeclLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallElab
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerBody
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerBridge
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDLowerAt
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundModuleReloc
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCode

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: typed lowering of `LCTree` bodies, and `Task.lcFnBodies`

* `lowerAt_lowTyped`: `ParamKTreesLowerBody.lowerAt_lowTyped` with a read of any local bound to
  itself in place of the parameter leaf.
* `lowTyped_typedAt`: elaboration's typed tree is `LowTyped` (`ParamKTreesLowerBridge`).
* `shaped_of_reloc`, `noHints_of_reloc`, `setLocal_of_reloc`, `body_of_reloc`: located bodies.
* `lowerAt_typedSet`, `mapM_tail`, `mapM_code`: the writes and the value, from the production
  entry state after the declarations (`mapM_dDecls_entry`).
* `lcFnBody_of`, `lcFnBodies_of`: the per-function obligation, from `callsOk` and the depth
  bound. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallBody

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody (hints_eq_empty)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge
  (isEmpty_of_relocHints valType_cell litTyped_i32 litTyped_i64)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab
  (cell_range typedAt_cells)

variable {t : Silmaril.Wasm.IntType} {n0 : Nat}

/-! ## The traversal -/

/-- **The traversal.** A `LowTyped` body lowers to the tree's code at any fuel above its depth
plus two, leaving the state unchanged. -/
theorem lowerAt_lowTyped (L : Lower.GC.LEnv) (T : Typing) (st : Lower.LState)
    (hloc : ∀ k : Fin n0,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (hremap : ∀ x, T.info.remap x = x) {t : Silmaril.Wasm.IntType} {c : LCTree t n0}
    {ti : TypedInstr} (hty : LCTree.LowTyped T t c ti) :
    ∀ n, c.depth + 2 ≤ n →
      ((Lower.lowerAt (Lower.lanesWith L) n ti).run T).run st = .ok (c.tcode, st) := by
  open Lower in
  induction hty with
  | «local» k x a h hx hh =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hw : st.locals.lookup x.desc = some (Convert.localName k.val) := hx ▸ hloc k
    simp only [lowerAt, lowerDescWith, Instr.desc, Instr.hints, attachHintsLast, hh]
    simp [ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read,
      readThe, liftE, pure, ReaderT.pure, StateT.pure, StateT.get, Except.pure, Except.bind, bind,
      ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get, liftM, monadLift,
      MonadLift.monadLift, MonadLiftT.monadLift, hw, LCTree.tcode]
  | lit32 b op a ai h hi hop hh hT =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact lowerAt_typedIntLit _ n T st b op a ai h hi hop hh hT
  | lit64 b op a ai ac h hi hc hop hh hhc hT =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp only [LCTree.depth] at hn; omega⟩
    exact lowerAt_typedI64Lit _ n T st b op a ai ac h hi hc hop hh hhc hT
  | @bin u o a b op ta tb an h hop hh hT _ _ iha ihb =>
    intro n hn
    simp only [LCTree.depth] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ea := iha n (by omega)
    have eb := ihb n (by omega)
    simp only [ReaderT.run, StateT.run] at ea eb
    simp only [lowerAt, lowerDescWith, Instr.desc, Instr.hints, attachHintsLast, hh]
    have hbo := binop_intBinOp o op.desc hop u
    cases u <;>
    simp_all [ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read,
      readThe, liftE, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, bind,
      ReaderT.bind, StateT.bind, operandType, LCTree.tcode, ival]
  | rot o a b m ta tb am an hm h hop hmn hh hT _ _ iha ihb =>
    intro n hn
    simp only [LCTree.depth] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact lowerAt_rot L n o hop ta tb m am an hm h hmn _ hh T st hT _ _
      (iha n (by omega)) (ihb n (by omega))
  | call j a b l am an hm h ta tb hc hh _ _ iha ihb =>
    obtain rfl := hints_eq_empty h hh
    intro n hn
    simp only [LCTree.depth] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ea := iha n (by omega)
    have eb := ihb n (by omega)
    rw [lowerAt_directCall_tcall L n j l am hm [ta, tb] an hc T hremap st]
    simp only [ReaderT.run, StateT.run] at ea eb
    simp [List.mapM_cons, List.mapM_nil, ReaderT.run, StateT.run, bind, ReaderT.bind,
      StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, ea, eb, Except.map,
      LCTree.tcode]

/-! ## Elaboration's typed tree is `LowTyped` -/

theorem valType_typedAt (T : Typing) (base : Nat) (hi : StoreInv T.store base (kVal t))
    {c : LCTree t n0} {i : Instr Loc} (hs : c.Shaped i) (k : Nat) (hbase : base ≤ k)
    (hsize : k + c.cellCount ≤ T.store.nodes.size) :
    T.valType? (c.typedAt i k) = some (ival t) := by
  have hr := cell_range c k
  have hfb := find_bounds T.store base (kVal t) hi (c.cell k) (by omega) (by omega)
  simp only [Typing.valType?, Typing.types, typedAt_cells hs k]
  cases t <;> simp [Typing.unpack, hfb.2.2, ival, InferredType.default?, kVal,
    Convert.numType]

theorem lowTyped_typedAt (T : Typing) (base : Nat) (hi : StoreInv T.store base (kVal t))
    {c : LCTree t n0} {i : Instr Loc} (hs : c.Shaped i) (hh : c.NoHints i) (k : Nat)
    (hbase : base ≤ k) (hsize : k + c.cellCount ≤ T.store.nodes.size) :
    LCTree.LowTyped T t c (c.typedAt i k) := by
  induction hs generalizing k with
  | «local» k' x info hints hx =>
    exact .local k' x _ hints hx hh
  | lit b lo lop li lc =>
    cases t with
    | i32 =>
      simp only [LCTree.cellCount, litCells] at hsize
      show LCTree.LowTyped T .i32 (.lit b) (litTypedOf (litCoreAt b.toInt lo lop li) k)
      erw [litTyped_i32]
      refine .lit32 b _ _ _ {} {} rfl rfl ?_
      unfold typedIntLeaf
      split <;> exact valType_cell T base hi k hbase (by omega) _ _ _
    | i64 =>
      simp only [LCTree.cellCount, litCells] at hsize
      show LCTree.LowTyped T .i64 (.lit b)
        (litTypedOf (.mk (.cast (litCoreAt b.toInt lo lop li) (.ascribed .i64)) lc {}) k)
      erw [litTyped_i64]
      refine .lit64 b _ _ _ _ {} {} {} rfl rfl rfl ?_
      unfold typedI64Leaf
      split <;> exact valType_cell T base hi k hbase (by omega) _ _ _
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    obtain ⟨hh, hha, hhb⟩ := hh
    simp only [LCTree.cellCount] at hsize
    exact .bin o a b op _ _ _ hints hop hh (valType_typedAt T base hi ha k hbase (by omega))
      (iha hha k hbase (by omega)) (ihb hhb (k + a.cellCount) (by omega) (by omega))
  | rot o a b m finfo fhints ia ib info hints hrot hm ha hb iha ihb =>
    obtain ⟨hha, hhb⟩ := hh
    simp only [LCTree.cellCount] at hsize
    have hop : Convert.intBinOp o = none := by rcases hrot with rfl | rfl <;> rfl
    exact .rot o a b m _ _ _ _ {} {} hop hm rfl
      (valType_typedAt T base hi ha k hbase (by omega))
      (iha hha k hbase (by omega)) (ihb hhb (k + a.cellCount) (by omega) (by omega))
  | call j a b f cinfo chints ia ib info hints hf htg ha hb iha ihb =>
    obtain ⟨hh, hha, hhb⟩ := hh
    simp only [LCTree.cellCount] at hsize
    obtain ⟨fd, fl⟩ := f
    simp only at hf
    subst hf
    exact .call j a b fl _ _ chints hints _ _ rfl hh
      (iha hha k hbase (by omega)) (ihb hhb (k + a.cellCount) (by omega) (by omega))

theorem depth_le_elabDepth (c : LCTree t n0) : c.depth ≤ c.elabDepth := by
  induction c with
  | «local» _ => simp [LCTree.depth, LCTree.elabDepth]
  | lit _ => simp [LCTree.depth, LCTree.elabDepth]
  | bin _ a b iha ihb => simp only [LCTree.depth, LCTree.elabDepth]; omega
  | call _ a b iha ihb => simp only [LCTree.depth, LCTree.elabDepth]; omega

/-! ## Located bodies -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab (lit_of_reloc hints_of_reloc)
  in
theorem shaped_of_reloc (l : Loc) (c : LCTree t n0) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l c.wax) : c.Shaped i := by
  induction c generalizing i with
  | «local» k =>
    obtain ⟨d, info, hints⟩ := i
    cases d <;> simp [relocInstr, relocDesc, LCTree.wax, Convert.mk, Instr.noLoc,
      Instr.ofDesc] at h
    rename_i x
    exact .local k x info hints
      (by simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using h.1)
  | lit b =>
    obtain ⟨lo, lop, li, lc, rfl⟩ := lit_of_reloc l b i h
    exact .lit b lo lop li lc
  | bin o a b iha ihb =>
    obtain ⟨d, info, hints⟩ := i
    by_cases hr : o = .rotl ∨ o = .rotr
    · have hbody : (LCTree.bin o a b).wax =
          Convert.method (if o == .rotl then "rotl" else "rotr") a.wax [b.wax] := by
        rcases hr with rfl | rfl <;> rfl
      rw [hbody] at h
      cases d <;> simp [relocInstr, relocDesc, Convert.method, Convert.mk, Instr.noLoc,
        Instr.ofDesc] at h
      rename_i callee args
      obtain ⟨⟨hcal, hargs⟩, hh⟩ := h
      obtain ⟨cd, finfo, fhints⟩ := callee
      cases cd <;> simp [relocInstr, relocDesc] at hcal
      rename_i recv m
      rcases args with _ | ⟨ib, _ | ⟨_, _⟩⟩ <;> simp [relocInstrs] at hargs
      exact .rot o a b m finfo fhints recv ib info hints hr
        (by simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using hcal.1.2)
        (iha recv hcal.1.1) (ihb ib hargs)
    have h1 : o ≠ .rotl := fun e => hr (Or.inl e)
    have h2 : o ≠ .rotr := fun e => hr (Or.inr e)
    cases o <;> (try exact absurd rfl h1) <;> (try exact absurd rfl h2) <;>
      (cases d <;> simp [relocInstr, relocDesc, LCTree.wax, binBody, Convert.intBinOp,
        Convert.mk, Instr.noLoc, Instr.ofDesc] at h) <;>
      (rename_i op ia ib
       have hop := congrArg Located.desc h.1.1
       simp only [relocLocated, Convert.L, Located.noLoc] at hop
       exact .bin _ a b op ia ib info hints (by rw [hop]; rfl) (iha ia h.1.2.1)
         (ihb ib h.1.2.2))
  | call j a b iha ihb =>
    obtain ⟨d, info, hints⟩ := i
    cases d <;> simp [relocInstr, relocDesc, LCTree.wax, Convert.mk, Instr.noLoc,
      Instr.ofDesc] at h
    rename_i callee args
    obtain ⟨⟨hcal, hargs⟩, hh⟩ := h
    obtain ⟨cd, cinfo, chints⟩ := callee
    cases cd <;> simp [relocInstr, relocDesc] at hcal
    rename_i f
    have htg : hints.targets = none := by
      have := congrArg Hints.targets hh
      simp only [relocHints, Option.map_none] at this
      exact Option.map_eq_none_iff.mp this
    rcases args with _ | ⟨ia, _ | ⟨ib, _ | ⟨_, _⟩⟩⟩ <;> simp [relocInstrs] at hargs
    exact .call j a b f cinfo chints ia ib info hints
      (by simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using hcal.1) htg
      (iha ia hargs.1) (ihb ib hargs.2)

theorem noHints_of_reloc (l : Loc) {c : LCTree t n0} {i : Instr Loc} (hs : c.Shaped i)
    (h : relocInstr l i = relocInstr l c.wax) : c.NoHints i := by
  induction hs with
  | «local» k x info hints hx =>
    simp only [relocInstr, LCTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc,
      Instr.mk.injEq] at h
    exact isEmpty_of_relocHints l hints h.2.2
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    simp only [LCTree.wax, binBody, hop, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr,
      relocDesc, Instr.mk.injEq, InstrDesc.binOp.injEq] at h
    exact ⟨isEmpty_of_relocHints l hints h.2.2, iha h.1.2.1, ihb h.1.2.2⟩
  | rot o a b m finfo fhints ia ib info hints hrot hm ha hb iha ihb =>
    have hbody : (LCTree.bin o a b).wax =
        Convert.method (if o == .rotl then "rotl" else "rotr") a.wax [b.wax] := by
      rcases hrot with rfl | rfl <;> rfl
    rw [hbody] at h
    simp only [Convert.method, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr, relocDesc,
      relocInstrs, Instr.mk.injEq, InstrDesc.call.injEq, InstrDesc.structGet.injEq,
      List.cons.injEq] at h
    exact ⟨iha h.1.1.1.1, ihb h.1.2.1⟩
  | lit b lo lop li lc => cases t <;> trivial
  | call j a b f cinfo chints ia ib info hints hf htg ha hb iha ihb =>
    simp only [LCTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr, relocDesc,
      relocInstrs, Instr.mk.injEq, InstrDesc.call.injEq, List.cons.injEq] at h
    exact ⟨isEmpty_of_relocHints l hints h.2.2, iha h.1.2.1, ihb h.1.2.2.1⟩

theorem setLocal_of_reloc (l : Loc) (k : Nat) (e : LCTree t n0) (j : Instr Loc)
    (h : relocInstr l j = relocInstr l
      (Convert.mk (.set (Convert.ident (Convert.localName k)) none e.wax))) :
    e.SetLocal k j := by
  have hh := Param.BoundModuleRelocP.hints_of_reloc (d := .set (Convert.ident
    (Convert.localName k)) none e.wax) h
  obtain ⟨d, info, hints⟩ := j
  simp only [Convert.mk, Instr.noLoc, relocInstr] at h
  injection h with hd _ _
  cases d <;> simp only [relocDesc, reduceCtorEq] at hd
  rename_i x op v
  injection hd with hx hop hv
  cases op with
  | some _ => simp at hop
  | none =>
    have hs := shaped_of_reloc l e v hv
    refine ⟨x, v, info, hints, rfl, ?_, hs, hh, noHints_of_reloc l hs hv⟩
    simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using hx

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDLowerAt in
/-- A body relocation-equal to `lcWax f`: declarations, writes and the value. -/
theorem body_of_reloc (l : Loc) (f : LCFn) (bs : List (Instr Loc))
    (h : relocInstrs l bs = relocInstrs l (lcWax f)) :
    ∃ ds js i, bs = ds ++ js ++ [i] ∧ List.Forall₂ (DeclShaped f.t) (dDeclIdx f.nl) ds ∧
      List.Forall₂ (fun w j => w.2.SetLocal w.1.val j) f.ws js ∧ f.e.Shaped i ∧
      f.e.NoHints i := by
  have hdecl : (List.range f.nl).map (fun j => (DStmt.decl (2 + j)).wax f.t) =
      (dDeclIdx f.nl).map (fun k => (DStmt.decl k).wax f.t) := by
    simp [dDeclIdx, Function.comp_def]
  rw [relocInstrs_eq_map, relocInstrs_eq_map, lcWax, hdecl, List.append_assoc] at h
  obtain ⟨ds, rest, rfl, hds, hrest⟩ := split_map_eq _ bs _ _ h
  obtain ⟨js, irs, rfl, hjs, hi⟩ := split_map_eq _ rest _ _ hrest
  rcases irs with _ | ⟨i, _ | ⟨_, _⟩⟩ <;> simp at hi
  have hs := shaped_of_reloc l f.e i hi
  refine ⟨ds, js, i, by simp, ?_, ?_, hs, noHints_of_reloc l hs hi⟩
  · exact forall₂_map_flip (R := fun x y => relocInstr l x = relocInstr l y)
      (fun k => (DStmt.decl k).wax f.t) ds _
      (fun x k _ h => declShaped_of_reloc _ f.t k x h) (forall₂_of_map_eq _ ds _ hds)
  · exact forall₂_map_flip (R := fun x y => relocInstr l x = relocInstr l y)
      (fun w => Convert.mk (.set (Convert.ident (Convert.localName w.1.val)) none w.2.wax)) js _
      (fun x w _ h => setLocal_of_reloc _ w.1.val w.2 x h)
      (forall₂_of_map_eq _ js _ hjs)

/-! ## Lowering the writes and the value -/

theorem lowerAt_typedSet (L : Lower.GC.LEnv) (T : Typing) (st : Lower.LState)
    (hloc : ∀ k : Fin n0,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (hremap : ∀ x, T.info.remap x = x) (n : Nat) {k : Nat} (e : LCTree t n0) (x : Ident)
    (v : Instr Loc) (info : Loc) (hints : Hints) (hx : x.desc = Convert.localName k) (w : String)
    (hw : st.locals.lookup (Convert.localName k) = some w)
    (hhs : Lower.Hints.isEmpty hints = true) (c : Nat)
    (hty : LCTree.LowTyped T t e (e.typedAt v c)) (hd : e.depth + 2 ≤ n) :
    ((Lower.lowerAt (Lower.lanesWith L) (n + 1)
        (e.typedSetAt (.mk (.set x none v) info hints) c)).run T).run st =
      .ok (e.tcode ++ [.localSet (.id w)], st) := by
  have hrv := lowerAt_lowTyped L T st hloc hremap hty n hd
  simp only [ReaderT.run, StateT.run] at hrv ⊢
  rw [show Lower.lowerAt (Lower.lanesWith L) (n + 1)
      (e.typedSetAt (.mk (.set x none v) info hints) c) =
      (do
        let code ← Lower.lowerDescWith (Lower.lanesWith L) (Lower.lowerAt (Lower.lanesWith L) n)
          (e.typedSetAt (.mk (.set x none v) info hints) c)
        Lower.liftE (Lower.attachHintsLast (← read).info.remap hints code)) from rfl]
  unfold Lower.lowerDescWith
  simp only [LCTree.typedSetAt, Instr.desc, bind, ReaderT.bind, StateT.bind, Except.bind, read,
    readThe, MonadReaderOf.read, ReaderT.read, get, getThe, MonadStateOf.get, StateT.get, pure,
    ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, hrv, hx, hw]
  simp [Lower.liftE, Lower.attachHintsLast, hhs, ReaderT.bind, StateT.bind, Except.bind, bind,
    pure, ReaderT.pure, StateT.pure, Except.pure, monadLift, MonadLift.monadLift, liftM]

theorem lcCells_cons (w : Fin n0 × LCTree t n0) (ws : List (Fin n0 × LCTree t n0)) :
    lcCells (w :: ws) = w.2.cellCount + lcCells ws := by simp [lcCells]

/-- Lowering the writes, then the value, from a state binding every `x_k`, `k < n`, to
itself. -/
theorem mapM_tail (L : Lower.GC.LEnv) (S : Store) (info : TypeInfo)
    (hremap : ∀ x, info.remap x = x) (st : Lower.LState) (base : Nat)
    (hlk : ∀ k, k < n0 → st.locals.lookup (Convert.localName k) = some (Convert.localName k))
    (hinv : StoreInv S base (kVal t)) (e : LCTree t n0) (i : Instr Loc) (hsh : e.Shaped i)
    (hnh : e.NoHints i) (hd : e.depth + 2 ≤ Lower.dispatchFuel) :
    ∀ (ws : List (Fin n0 × LCTree t n0)) (js : List (Instr Loc)) (c : Nat),
      List.Forall₂ (fun w j => w.2.SetLocal w.1.val j) ws js →
      (∀ w ∈ ws, w.2.depth + 2 ≤ 99999) → base ≤ c →
      c + lcCells ws + e.cellCount ≤ S.nodes.size →
      (((lcTypedSets ws js c ++ [e.typedAt i (c + lcCells ws)]).mapM
          (Lower.lowerWith (Lower.lanesWith L))).run ⟨S, info⟩).run st =
        .ok (ws.map (fun w => w.2.tcode ++
            [(.localSet (.id (Convert.localName w.1.val)) : Target.TInstr)]) ++ [e.tcode], st)
  | [], [], c, .nil, _, hbc, hsize => by
    simp only [lcTypedSets, List.nil_append, List.map_nil, lcCells, List.sum_nil,
      Nat.add_zero] at hsize ⊢
    exact ParamOpTreeCode.mapM_singleton _ _ _ _ _
      (lowerAt_lowTyped L ⟨S, info⟩ st (fun k => hlk k.val k.isLt) hremap
        (lowTyped_typedAt ⟨S, info⟩ base hinv hsh hnh c hbc hsize) _ hd)
  | w :: ws, j :: js, c, .cons hwj hrest, hw, hbc, hsize => by
    obtain ⟨x, v, inf, hints, rfl, hx, hv, hhs, hvh⟩ := hwj
    rw [lcCells_cons] at hsize
    simp only [lcTypedSets, List.cons_append, List.map_cons]
    refine ParamPwSeqElab.mapM_cons_ok _ _ _ _ _ _ _ ?_ ?_
    · exact lowerAt_typedSet L ⟨S, info⟩ st (fun k => hlk k.val k.isLt) hremap 99999 w.2 x v inf
        hints hx _ (hlk w.1.val w.1.isLt) hhs c
        (lowTyped_typedAt ⟨S, info⟩ base hinv hv hvh c hbc
          (show c + w.2.cellCount ≤ S.nodes.size by omega)) (hw w (by simp))
    · have h := mapM_tail L S info hremap st base hlk hinv e i hsh hnh hd ws js
        (c + w.2.cellCount) hrest (fun w' hw' => hw w' (by simp [hw'])) (by omega) (by omega)
      rwa [show c + w.2.cellCount + lcCells ws = c + (w.2.cellCount + lcCells ws) by omega]
        at h

/-- **Lowering the typed body** from the function-entry state. -/
theorem mapM_code (L : Lower.GC.LEnv) (S : Store) (info : TypeInfo)
    (hremap : ∀ x, info.remap x = x) (nl : Nat) (ws : List (Fin (2 + nl) × LCTree t (2 + nl)))
    (e : LCTree t (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1.val j) ws js)
    (hw : ∀ w ∈ ws, w.2.depth + 2 ≤ 99999) (hsh : e.Shaped i) (hnh : e.NoHints i)
    (hd : e.depth + 2 ≤ Lower.dispatchFuel)
    (hinv : StoreInv S 3 (kVal t)) (hsize : 3 + nl + lcCells ws + e.cellCount ≤ S.nodes.size) :
    (((ds.map typedDeclAt ++ lcTypedSets ws js (3 + nl) ++
        [e.typedAt i (3 + nl + lcCells ws)]).mapM
          (Lower.lowerWith (Lower.lanesWith L))).run ⟨S, info⟩).run
        (Fragment.lowerEntry none (treeSign t).params) =
      .ok (ds.map (fun _ => []) ++ (ws.map (fun w => w.2.tcode ++
            [(.localSet (.id (Convert.localName w.1.val)) : Target.TInstr)]) ++ [e.tcode]),
        declsFrom (Fragment.lowerEntry none (treeSign t).params) (tval t) (dDeclIdx nl)) := by
  obtain ⟨hd1, -, hlk⟩ := mapM_dDecls_entry (Lower.lanesWith L) ⟨S, info⟩ t nl ds hds
  rw [List.append_assoc]
  exact ParamDSeqElab.mapM_append_ok _ _ _ _ _ _ _ _ _ hd1
    (mapM_tail L S info hremap _ 3 hlk hinv e i hsh hnh hd ws js (3 + nl) hjs hw (by omega)
      hsize)

/-! ## The per-function obligation -/

theorem le_foldr_max (l : List Nat) (b : Nat) : b ≤ l.foldr max b ∧ ∀ x ∈ l, x ≤ l.foldr max b := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨le_trans ih.1 (Nat.le_max_right _ _), Nat.le_max_left _ _,
      fun x hx => le_trans (ih.2 x hx) (Nat.le_max_right _ _)⟩

theorem elabDepth_le_lcDepth (fs : List (String × LCFn)) (p : String × LCFn) (hp : p ∈ fs) :
    p.2.elabDepth ≤ lcDepth fs :=
  (le_foldr_max _ 0).2 _ (List.mem_map_of_mem hp)

theorem e_le_elabDepth (f : LCFn) : f.e.elabDepth ≤ f.elabDepth := (le_foldr_max _ _).1

theorem w_le_elabDepth (f : LCFn) (w : Fin (2 + f.nl) × LCTree f.t (2 + f.nl)) (hw : w ∈ f.ws) :
    w.2.elabDepth ≤ f.elabDepth :=
  (le_foldr_max _ _).2 _ (List.mem_map_of_mem hw)

theorem flatten_code (f : LCFn) (ds : List (Instr Loc)) :
    (ds.map (fun _ => ([] : List Target.TInstr)) ++ (f.ws.map (fun w => w.2.tcode ++
        [(.localSet (.id (Convert.localName w.1.val)) : Target.TInstr)]) ++ [f.e.tcode])).flatten =
      lcTcode f := by
  simp [lcTcode, List.flatten_append, List.flatMap, Function.comp_def]

theorem mK_widths (fs : List (String × LCFn)) :
    (mK (lcFns fs)).map (·.2.1) = fs.map (·.2.t) := by
  simp [mK, lcFns, LCFn.toM, Function.comp_def]

/-- **One function's body obligation**, from its calls' widths and the depth bound. -/
theorem lcFnBody_of (fs : List (String × LCFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs)
    (hlen : Ls.length = fs.length) (f : LCFn) (L : KFnLocs)
    (hc : f.callsOk (fs.map (·.2.t)) = true) (hd : f.elabDepth + 3 ≤ Elab.dispatchFuel)
    (hB : relocInstrs Loc.dummy L.body = relocInstrs Loc.dummy (lcWax f)) :
    LCFnBody (kFieldCtxAt (mK (lcFns fs)) T0 T1 Ls) (kEnvAt (mK (lcFns fs)) T0 T1 Ls) f L := by
  obtain ⟨ds, js, i, hbody, hds, hjs, hsh, hnh⟩ := body_of_reloc Loc.dummy f L.body hB
  have hd' : f.elabDepth ≤ 99997 := by unfold Elab.dispatchFuel at hd; omega
  simp only [LCFn.callsOk, Bool.and_eq_true, List.all_eq_true] at hc
  have hlen' : Ls.length = (mK (lcFns fs)).length := by simp [mK, lcFns, hlen]
  have hsig : ∀ j, (fs.map (·.2.t))[j]? = some f.t →
      ({ kEnvAt (mK (lcFns fs)) T0 T1 Ls with globals := [] } : ModuleEnv).functions.lookup
        (Convert.funcName j) = some (kSig f.t) := by
    intro j hj
    rw [← mK_widths] at hj
    exact KTreesBodyElab.kEnvAt_lookup _ T0 T1 Ls hlen' j f.t hj
  have he := e_le_elabDepth f
  obtain ⟨st, hrun, hsz, hinv⟩ := elabFuncWith_lc
    (Lower.funcRefsOf (ktreesAstAt (mK (lcFns fs)) T0 T1 Ls) false)
    { kEnvAt (mK (lcFns fs)) T0 T1 Ls with globals := [] } (fs.map (·.2.t)) hsig f.nl f.ws f.e
    ds js i hds hjs (fun w hw => ⟨hc.1 w hw, by have := w_le_elabDepth f w hw; omega⟩) hsh hc.2
    (by omega) L.field ⟨Convert.localName 0, L.x0⟩ ⟨Convert.localName 1, L.x1⟩ rfl rfl
  obtain ⟨L', hL'⟩ : ∃ L', (kFieldCtxAt (mK (lcFns fs)) T0 T1 Ls).lanes = Lower.lanesWith L' :=
    ⟨_, rfl⟩
  have hcode := mapM_code L' st
    { (kFieldCtxAt (mK (lcFns fs)) T0 T1 Ls).info with sideRemap := fun _ _ => none }
    (remap_kFieldCtxAt _ T0 T1 Ls) f.nl f.ws f.e ds js i hds hjs
    (fun w hw => by
      have := depth_le_elabDepth w.2; have := w_le_elabDepth f w hw; omega)
    hsh hnh (by have := depth_le_elabDepth f.e; unfold Lower.dispatchFuel; omega) hinv
    (by omega)
  have halloc := (mapM_dDecls_entry (Lower.lanesWith L')
    ⟨st, { (kFieldCtxAt (mK (lcFns fs)) T0 T1 Ls).info with sideRemap := fun _ _ => none }⟩
    f.t f.nl ds hds).2.1
  unfold LCFnBody
  rw [hL']
  refine ⟨_, st, _, _, ?_, hcode, flatten_code f ds, ?_⟩
  · rw [hbody]; exact hrun
  · rw [halloc]; rfl

/-- **`Task.lcFnBodies`** from well-typed calls and the depth bound. -/
theorem lcFnBodies_of (fs : List (String × LCFn)) (hc : lcCallsOk fs = true)
    (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel) : Task.lcFnBodies fs := by
  intro T0 T1 Ls hlen hB x hx
  have hmem : x.1 ∈ fs := (List.of_mem_zip hx).1
  simp only [lcCallsOk, List.all_eq_true] at hc
  exact lcFnBody_of fs T0 T1 Ls hlen x.1.2 x.2 (hc _ hmem)
    (by have := elabDepth_le_lcDepth fs x.1 hmem; omega) (hB x hx)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallBody
