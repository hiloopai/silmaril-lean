module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowerBody.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Thms

@[expose] public section

/-! # Proofs: production lowering of a `LowTyped` `BTree` body to `btTcode`

The parameter and infix steps are those of `KTreesLowerBody.lowerAt_lowTyped`. The block step
unfolds production `lowerDescWith` to its lane loop. The control lane is first in `lanesWith`
and owns `.block`. Its `lowerOwned` reads the declared result through `blockTypeOf` (`[T]` is
non-empty, so `blockType remap ⟨[], [T]⟩ = some (.valType T)`), then lowers the body with
`inside none (lowerSeq …)`. `inside` restores the labels and locals it saved, so the
traversal's state is quantified inside the induction. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeLowerBody

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem valType_numType (t : Silmaril.Wasm.IntType) (remap : String → String) :
    valType remap (Convert.numType (.int t)) = tval t := by
  cases t <;> rfl

theorem hints_empty (h : Hints) (hh : Hints.isEmpty h = true) : h = {} := by
  obtain ⟨b, f, t⟩ := h
  simp only [Hints.isEmpty, Bool.and_eq_true, Option.isNone_iff_eq_none] at hh
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
  rfl

/-- **The traversal.** A `LowTyped` body lowers to `btTcode t e` at any fuel above its depth
plus two, from any state binding both parameters to themselves, leaving the state unchanged. -/
theorem lowerAt_bTree (L : GC.LEnv) (T : Typing)
    {t : Silmaril.Wasm.IntType} {e : BTree} {ti : TypedInstr} (hty : BTree.LowTyped T t e ti) :
    ∀ n, e.depth + 2 ≤ n → ∀ st : LState,
      (∀ k : Fin 2,
        st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) →
      ((lowerAt (lanesWith L) n ti).run T).run st = .ok (btTcode t e, st) := by
  induction hty with
  | param k x a h hx hh =>
    intro n hn st hloc
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hw : st.locals.lookup x.desc = some (Convert.localName k.val) := hx ▸ hloc k
    simp only [lowerAt, lowerDescWith, Instr.desc, Instr.hints, attachHintsLast, hh]
    simp [ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read,
      readThe, liftE, pure, ReaderT.pure, StateT.pure, StateT.get, Except.pure, Except.bind, bind,
      ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get, liftM, monadLift,
      MonadLift.monadLift, MonadLiftT.monadLift, hw, btTcode]
  | bin o a b op ta tb an h hop hh hT _ _ iha ihb =>
    intro n hn st hloc
    simp only [BTree.depth] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ea := iha n (by omega) st hloc
    have eb := ihb n (by omega) st hloc
    simp only [ReaderT.run, StateT.run] at ea eb
    simp only [lowerAt, lowerDescWith, Instr.desc, Instr.hints, attachHintsLast, hh]
    have hbo := binop_intBinOp o op.desc hop t
    cases t <;>
    simp_all [ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read,
      readThe, liftE, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, bind,
      ReaderT.bind, StateT.bind, operandType, btTcode, ival]
  | rot o a b m ta tb am an hm h hop hmn hh hT _ _ iha ihb =>
    intro n hn st hloc
    simp only [BTree.depth] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact lowerAt_rot L n o hop ta tb m am an hm h hmn t hh T st hT _ _
      (iha n (by omega) st hloc) (ihb n (by omega) st hloc)
  | blk e j l a h hh _ ih =>
    intro n hn st hloc
    simp only [BTree.depth] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain rfl := hints_empty h hh
    obtain ⟨ns, locs, alloc, ret, labs⟩ := st
    simp only [lowerAt, lowerDescWith, Instr.desc, Instr.hints]
    rcases ret with _ | ⟨r, d⟩
    · have ej' := ih n (by omega) ⟨ns, locs, alloc, none, labs⟩ hloc
      generalize lowerAt (lanesWith L) n = R at ej' ⊢
      simp only [ReaderT.run, StateT.run] at ej'
      simp [lanesWith, Control.lane, Control.owns, Control.lowerOwned, blockTypeOf,
        Lower.blockType, valType_numType, inside, pushLabel, lowerHooksOf, Instr.desc, Instr.info,
        ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe,
        liftE, pure, StateT.pure, Except.pure, Except.bind, bind, ReaderT.bind, StateT.bind, get,
        getThe, MonadStateOf.get, modify, modifyGet, MonadStateOf.modifyGet, ej', btTcode,
        attachHintsLast, Functor.map, StateT.map, ReaderT.pure, liftM, monadLift,
        MonadLift.monadLift, MonadLiftT.monadLift, StateT.get, StateT.modifyGet, hh]
    · have ej' := ih n (by omega) ⟨ns, locs, alloc, some (r, d + 1), labs⟩ hloc
      generalize lowerAt (lanesWith L) n = R at ej' ⊢
      simp only [ReaderT.run, StateT.run] at ej'
      simp [lanesWith, Control.lane, Control.owns, Control.lowerOwned, blockTypeOf,
        Lower.blockType, valType_numType, inside, pushLabel, lowerHooksOf, Instr.desc, Instr.info,
        ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe,
        liftE, pure, StateT.pure, Except.pure, Except.bind, bind, ReaderT.bind, StateT.bind, get,
        getThe, MonadStateOf.get, modify, modifyGet, MonadStateOf.modifyGet, ej', btTcode,
        attachHintsLast, Functor.map, StateT.map, ReaderT.pure, liftM, monadLift,
        MonadLift.monadLift, MonadLiftT.monadLift, StateT.get, StateT.modifyGet, hh]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeLowerBody
