module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopLower.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteTopLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Lower

private theorem mapM_loop_one {m : Type → Type} [Monad m] {α β} (f : α → m β) (x : α) :
    List.mapM.loop f [x] [] = (do let y ← f x; pure [y]) := by
  simp [List.mapM.loop]

private theorem mapM_loop_one_run (f : TypedInstr → LowerM (List Target.TInstr))
    (x : TypedInstr) (T : Typing) (σ σ' : LState) (ys : List Target.TInstr)
    (h : ((f x).run T).run σ = .ok (ys, σ')) :
    ((List.mapM.loop f [x] []).run T).run σ = .ok ([ys], σ') := by
  simp [mapM_loop_one, h]

private theorem inside_none_run_self {α : Type} (k : LowerM α) (T : Typing)
    (st : LState) (hret : st.retLabel = none) (x : α)
    (h : (k.run T).run st = .ok (x, st)) :
    ((inside none k).run T).run st = .ok (x, st) := by
  cases st with
  | mk ns locals allocated retLabel labels =>
    simp only at hret
    subst retLabel
    simp only [inside, pushLabel, ReaderT.run, StateT.run, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, bind, ReaderT.bind, StateT.bind,
      get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure,
      Except.bind, Except.pure, liftM, monadLift, MonadLift.monadLift,
      MonadLiftT.monadLift]
    change k T { ns := ns, locals := locals, allocated := allocated, labels := labels } =
      .ok (x, { ns := ns, locals := locals, allocated := allocated, labels := labels }) at h
    rw [h]

theorem lowerAt_i32_if (L : GC.LEnv) (T : Typing)
    {c a b : BTree} {ci ai bi : TypedInstr}
    (hc : BTree.LowTyped T .i32 c ci)
    (ha : BTree.LowTyped T .i32 a ai)
    (hb : BTree.LowTyped T .i32 b bi)
    (N : Nat) (hN : max c.depth (max a.depth b.depth) + 3 ≤ N)
    (st : LState)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (hret : st.retLabel = none)
    (lc la lb : Loc) (info : Annot) :
    ((lowerAt (lanesWith L) N
      (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩
        ci ⟨[ai], la⟩ (some ⟨[bi], lb⟩)) info {}) ).run T).run st =
      .ok (btTcode .i32 c ++
        [.if none (some (.valType (tval .i32))) (btTcode .i32 a) (btTcode .i32 b)], st) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    refine ⟨N - 1, ?_⟩
    omega
  have hc' := lowerAt_bTree L T hc n (by omega) st hloc
  have ha' := lowerAt_bTree L T ha n (by omega) st hloc
  have hb' := lowerAt_bTree L T hb n (by omega) st hloc
  have haLoop : ((List.mapM.loop (lowerAt (lanesWith L) n) [ai] []).run T).run st =
      .ok ([btTcode .i32 a], st) :=
    mapM_loop_one_run _ _ _ _ _ (btTcode .i32 a) ha'
  have hbLoop : ((List.mapM.loop (lowerAt (lanesWith L) n) [bi] []).run T).run st =
      .ok ([btTcode .i32 b], st) :=
    mapM_loop_one_run _ _ _ _ _ (btTcode .i32 b) hb'
  have hseqA := ha'
  have hseqB := hb'
  have hinsA := inside_none_run_self _ T st hret _ hseqA
  have hinsB := inside_none_run_self _ T st hret _ hseqB
  let I : TypedInstr := .mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩
    ci ⟨[ai], la⟩ (some ⟨[bi], lb⟩)) info {}
  have hm (h : LowerHooks) : ((Methods.lane.run h I).run T).run st = .ok (none, st) := by
    rfl
  have hmem (h : LowerHooks) : ((Memory.lane.run h I).run T).run st = .ok (none, st) := by
    rfl
  have hsimd (h : LowerHooks) : ((Simd.lane.run h I).run T).run st = .ok (none, st) := by
    rfl
  have hgc (h : LowerHooks) : (((GC.lane L).run h I).run T).run st = .ok (none, st) := by
    rfl
  have hh (h : LowerHooks) : ((Handlers.lane.run h I).run T).run st = .ok (none, st) := by
    rfl
  have hcalls (h : LowerHooks) : ((Calls.lane.run h I).run T).run st = .ok (none, st) := by
    rfl
  have howns : Control.owns I.desc = true := by
    rfl
  have hpush : (pushLabel none).run T st = .ok ((), st) := by
    cases st with
    | mk ns locals allocated retLabel labels =>
      simp only at hret
      subst retLabel
      rfl
  generalize hR : lowerAt (lanesWith L) n = R at haLoop hbLoop ⊢
  change ((lowerAt (lanesWith L) (n + 1) I).run T).run st = _
  simp only [lowerAt, lowerDescWith, Instr.desc, Instr.info, Instr.hints]
  simp only [hR]
  simp only [I, howns, ↓reduceIte]
  simp [I, Instr.mk, Instr.desc, InstrDesc.if_, Control.lane, Control.owns, Control.lowerOwned, blockTypeOf,
    Lower.blockType, inside, pushLabel, lowerHooksOf, ReaderT.run, StateT.run,
    read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe, liftE,
    pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, bind, ReaderT.bind,
    StateT.bind, get, getThe, MonadStateOf.get, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, hc', ha', hb', btTcode, tval,
    Convert.numType, attachHintsLast, hret, hR, lanesWith, forIn, ForIn.forIn, List.forIn_cons,
    List.forIn_nil, List.mapM, List.mapM_cons, List.mapM_nil, Option.map, mapM_loop_one,
    mapM_loop_one_run, haLoop, hbLoop, hseqA, hseqB, hinsA, hinsB, howns, hpush, hm, hmem, hsimd, hgc, hh,
    hcalls]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteTopLower
