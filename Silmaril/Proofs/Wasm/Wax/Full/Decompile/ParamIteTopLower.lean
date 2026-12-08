module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopLower.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteTopLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Lower

private theorem valType_numType (t : Silmaril.Wasm.IntType) (remap : String → String) :
    valType remap (Convert.numType (.int t)) = tval t := by
  cases t <;> rfl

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
    (la lb : Loc) (info : Annot) :
    ((lowerAt (lanesWith L) N
      (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩
        ci ⟨[ai], la⟩ (some ⟨[bi], lb⟩)) info {}) ).run T).run st =
      .ok (btTcode .i32 c ++
        [.if none (some (.valType (tval .i32))) (btTcode .i32 a) (btTcode .i32 b)], st) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hc' := lowerAt_bTree L T hc n (by omega) st hloc
  have ha' := lowerAt_bTree L T ha n (by omega) st hloc
  have hb' := lowerAt_bTree L T hb n (by omega) st hloc
  obtain ⟨ns, locs, alloc, ret, labs⟩ := st
  simp only at hret
  subst ret
  simp only [lowerAt, lowerDescWith, Instr.desc, Instr.hints]
  generalize lowerAt (lanesWith L) n = R at hc' ha' hb' ⊢
  simp only [ReaderT.run, StateT.run] at hc' ha' hb'
  simp [lanesWith, Control.lane, Control.owns, Control.lowerOwned, blockTypeOf,
    Lower.blockType, valType_numType, Hints.isEmpty,
    inside, pushLabel, lowerHooksOf, Instr.desc, Instr.info,
    ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe,
    liftE, pure, StateT.pure, Except.pure, Except.bind, bind, ReaderT.bind, StateT.bind, get,
    getThe, MonadStateOf.get, modify, modifyGet, MonadStateOf.modifyGet, hc', ha', hb',
    attachHintsLast, Functor.map, StateT.map, ReaderT.pure, liftM, monadLift,
    MonadLift.monadLift, MonadLiftT.monadLift, StateT.get, StateT.modifyGet]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteTopLower
