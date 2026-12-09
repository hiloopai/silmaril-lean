module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeTypedLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Thms

@[expose] public section

/-! # Proofs: production lowering of a `LowTyped` `STree` body to `stTcode`

* **Generic node steps** (`lowerDescWith_blk`, `lowerDescWith_ite`) hold for an arbitrary recursion
  `rec`. They unfold production `lowerDescWith` to its lane loop. The control lane is first in
  `lanesWith` and owns `.block` and `.if_`. Its declared result `[i32]` gives the block type
  `i32`, and it lowers each body with `inside none`, one label deeper (`deeperState`), restoring
  the labels and locals afterwards. The `if` condition is lowered in the current state.
* **The induction** (`lowerAt_sTree`) instantiates `rec := lowerAt (lanesWith L) n`. Leaves and
  infix operators take the steps of `BTreeLowerBody`; rotations take `KTreesLowerBody.lowerAt_rot`.

Two small facts (`valType_numType`, `hints_empty`) are private copies of `BTreeLowerBody`'s
internal ones, so that no other topic's proof module is imported. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeTypedLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

private theorem valType_numType (t : Silmaril.Wasm.IntType) (remap : String → String) :
    valType remap (Convert.numType (.int t)) = tval t := by
  cases t <;> rfl

private theorem hints_empty (h : Hints) (hh : Hints.isEmpty h = true) : h = {} := by
  obtain ⟨b, f, t⟩ := h
  simp only [Hints.isEmpty, Bool.and_eq_true, Option.isNone_iff_eq_none] at hh
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
  rfl

/-- **Generic block step**, for any recursion `rec`. -/
theorem lowerDescWith_blk (L : GC.LEnv) (rec : TypedInstr → LowerM (List Target.TInstr))
    (T : Typing) (j : TypedInstr) (l : Loc) (a : Annot) (st : LState) (cb : List Target.TInstr)
    (hb : ((rec j).run T).run (deeperState st) = .ok (cb, (deeperState st))) :
    ((lowerDescWith (lanesWith L) rec
        (.mk (.block none ⟨[], [Convert.numType (.int .i32)]⟩ ⟨[j], l⟩) a {})).run T).run st =
      .ok ([.block none (some (.valType (tval .i32))) cb], st) := by
  obtain ⟨ns, locs, alloc, ret, labs⟩ := st
  simp only [lowerDescWith, Instr.desc]
  rcases ret with _ | ⟨r, d⟩ <;>
  · simp only [deeperState, Option.map, ReaderT.run, StateT.run] at hb
    simp [lanesWith, Control.lane, Control.owns, Control.lowerOwned, blockTypeOf,
      Lower.blockType, valType_numType, inside, pushLabel, lowerHooksOf, Instr.desc, Instr.info,
      ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe,
      pure, StateT.pure, Except.pure, Except.bind, bind, ReaderT.bind, StateT.bind, get,
      getThe, MonadStateOf.get, modify, modifyGet, MonadStateOf.modifyGet, hb,
      Functor.map, StateT.map, ReaderT.pure, liftM, monadLift,
      MonadLift.monadLift, MonadLiftT.monadLift, StateT.get, StateT.modifyGet]

/-- **Generic `if` step**, for any recursion `rec`: the condition in the current state, both
branches one label deeper. -/
theorem lowerDescWith_ite (L : GC.LEnv) (rec : TypedInstr → LowerM (List Target.TInstr))
    (T : Typing) (ci ai bi : TypedInstr) (la lb : Loc) (an : Annot) (st : LState)
    (cc ca cb : List Target.TInstr)
    (hc : ((rec ci).run T).run st = .ok (cc, st))
    (ha : ((rec ai).run T).run (deeperState st) = .ok (ca, (deeperState st)))
    (hb : ((rec bi).run T).run (deeperState st) = .ok (cb, (deeperState st))) :
    ((lowerDescWith (lanesWith L) rec
        (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ci ⟨[ai], la⟩ (some ⟨[bi], lb⟩))
          an {})).run T).run st =
      .ok (cc ++ [.if none (some (.valType (tval .i32))) ca cb], st) := by
  obtain ⟨ns, locs, alloc, ret, labs⟩ := st
  simp only [lowerDescWith, Instr.desc]
  rcases ret with _ | ⟨r, d⟩ <;>
  · simp only [deeperState, Option.map, ReaderT.run, StateT.run] at hc ha hb
    simp [lanesWith, Control.lane, Control.owns, Control.lowerOwned, blockTypeOf,
      Lower.blockType, valType_numType,
      inside, pushLabel, lowerHooksOf, Instr.desc, Instr.info,
      ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe,
      pure, StateT.pure, Except.pure, Except.bind, bind, ReaderT.bind, StateT.bind, get,
      getThe, MonadStateOf.get, modify, modifyGet, MonadStateOf.modifyGet, hc, ha, hb,
      Functor.map, StateT.map, ReaderT.pure, liftM, monadLift,
      MonadLift.monadLift, MonadLiftT.monadLift, StateT.get, StateT.modifyGet]

theorem lowerAt_sTree (L : GC.LEnv) (T : Typing) {e : STree} {ti : TypedInstr}
    (hty : STree.LowTyped T e ti) :
    ∀ n, e.depth + 2 ≤ n → ∀ st : LState,
      (∀ k : Fin 2,
        st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) →
      ((lowerAt (lanesWith L) n ti).run T).run st = .ok (stTcode e, st) := by
  induction hty with
  | param k x a h hx hh =>
    intro n hn st hloc
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hw : st.locals.lookup x.desc = some (Convert.localName k.val) := hx ▸ hloc k
    simp only [lowerAt, lowerDescWith, Instr.desc, Instr.hints, attachHintsLast, hh]
    simp [ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read,
      readThe, liftE, pure, ReaderT.pure, StateT.pure, StateT.get, Except.pure, Except.bind, bind,
      ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get, liftM, monadLift,
      MonadLift.monadLift, MonadLiftT.monadLift, hw, stTcode]
  | bin o a b op ta tb an h hop hh hT _ _ iha ihb =>
    intro n hn st hloc
    simp only [STree.depth] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ea := iha n (by omega) st hloc
    have eb := ihb n (by omega) st hloc
    simp only [ReaderT.run, StateT.run] at ea eb
    simp only [lowerAt, lowerDescWith, Instr.desc, Instr.hints, attachHintsLast, hh]
    have hbo := binop_intBinOp o op.desc hop .i32
    simp_all [ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read,
      readThe, liftE, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, bind,
      ReaderT.bind, StateT.bind, operandType, stTcode, ival]
  | rot o a b m ta tb am an hm h hop hmn hh hT _ _ iha ihb =>
    intro n hn st hloc
    simp only [STree.depth] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact lowerAt_rot L n o hop ta tb m am an hm h hmn .i32 hh T st hT _ _
      (iha n (by omega) st hloc) (ihb n (by omega) st hloc)
  | blk e j l a h hh _ ih =>
    intro n hn st hloc
    simp only [STree.depth] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain rfl := hints_empty h hh
    have hd := lowerDescWith_blk L (lowerAt (lanesWith L) n) T j l a st (stTcode e)
      (ih n (by omega) (deeperState st) hloc)
    simp only [ReaderT.run, StateT.run] at hd
    simp [lowerAt, Instr.hints, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
      Except.bind, hd, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe, liftE,
      attachHintsLast, Hints.isEmpty, pure, ReaderT.pure, StateT.pure, Except.pure, stTcode]
  | ite c a b ci ai bi la lb an h hh _ _ _ ihc iha ihb =>
    intro n hn st hloc
    simp only [STree.depth] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain rfl := hints_empty h hh
    have hd := lowerDescWith_ite L (lowerAt (lanesWith L) n) T ci ai bi la lb an st
      (stTcode c) (stTcode a) (stTcode b) (ihc n (by omega) st hloc)
      (iha n (by omega) (deeperState st) hloc) (ihb n (by omega) (deeperState st) hloc)
    simp only [ReaderT.run, StateT.run] at hd
    simp [lowerAt, Instr.hints, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
      Except.bind, hd, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe, liftE,
      attachHintsLast, Hints.isEmpty, pure, ReaderT.pure, StateT.pure, Except.pure, stTcode]


/-- At production fuel, through `lowerWith`, under the dispatcher's current fixed fuel. -/
theorem lowerWith_sTree (L : GC.LEnv) (T : Typing) {e : STree} {ti : TypedInstr}
    (hty : STree.LowTyped T e ti) (hd : e.depth + 2 ≤ Lower.dispatchFuel) (st : LState)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) :
    ((lowerWith (lanesWith L) ti).run T).run st = .ok (stTcode e, st) :=
  lowerAt_sTree L T hty _ hd st hloc

/-- **The driver's `hcode` shape**: the one-instruction typed body, from the production entry
state of the `i32` tree signature, lowers to `[stTcode e]` and leaves the entry state. -/
theorem mapM_lowerWith_sTree_entry (L : GC.LEnv) (T : Typing) {e : STree} {ti : TypedInstr}
    (hty : STree.LowTyped T e ti) (hd : e.depth + 2 ≤ Lower.dispatchFuel) :
    (([ti].mapM (lowerWith (lanesWith L))).run T).run
        (Fragment.lowerEntry none (treeSign .i32).params) =
      .ok ([stTcode e], Fragment.lowerEntry none (treeSign .i32).params) := by
  have h := lowerWith_sTree L T hty hd _ (lowerEntry_treeSign_lookup .i32)
  simp only [ReaderT.run, StateT.run] at h
  simp [List.mapM_cons, List.mapM_nil, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, h, pure, ReaderT.pure, StateT.pure, Except.pure]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeTypedLower
