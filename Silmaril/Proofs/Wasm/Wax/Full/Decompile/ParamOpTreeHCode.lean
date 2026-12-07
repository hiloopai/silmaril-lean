module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeHCode.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeHCode

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Lower

/-- The production lowering runner maps a typed local-get with a successful local lookup to one
`local.get`, preserving the complete lowering state. The equation includes the dispatcher hint
attachment and its empty-hints continuation. -/
theorem lowerAt_get_local (lanes : List Lower.LowerLane) (n : Nat) (T : Typing) (st : LState)
    (k : Fin 2) (w : String)
    (hl : st.locals.lookup (Convert.localName k.val) = some w) :
    ((Lower.lowerAt lanes (n + 1)
      (.mk (.get (Convert.ident (Convert.localName k.val))) (annot #[] Loc.dummy) {})).run T).run st =
      .ok ([.localGet (.id w)], st) := by
  simp only [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Lower.attachHintsLast,
    Instr.hints]
  simp [Lower.Hints.isEmpty, ReaderT.run, StateT.run, read, MonadReader.read,
    MonadReaderOf.read, ReaderT.read, readThe, Lower.liftE, pure, ReaderT.pure,
    StateT.pure, StateT.get, Except.pure, Except.bind, bind, ReaderT.bind,
    StateT.bind, StateT.get, get, getThe, MonadStateOf.get, liftM, monadLift,
    MonadLift.monadLift, MonadLiftT.monadLift, Convert.ident, Convert.L, Located.noLoc, hl]

/-- The production `lowerAt` equation for a typed local-get with an arbitrary annotation and
empty hints. The annotation is the relocated source span carried by `OpTree.typedAt`. -/
theorem lowerAt_get_local_ann (lanes : List Lower.LowerLane) (n : Nat) (T : Typing) (st : LState)
    (x : Ident) (a : Annot) (w : String)
    (hl : st.locals.lookup x.desc = some w) :
    ((Lower.lowerAt lanes (n + 1)
      (.mk (.get x) a {})).run T).run st =
      .ok ([.localGet (.id w)], st) := by
  simp only [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Lower.attachHintsLast,
    Instr.hints]
  simp [Lower.Hints.isEmpty, ReaderT.run, StateT.run, read, MonadReader.read,
    MonadReaderOf.read, ReaderT.read, readThe, Lower.liftE, pure, ReaderT.pure,
    StateT.pure, StateT.get, Except.pure, Except.bind, bind, ReaderT.bind,
    StateT.bind, StateT.get, get, getThe, MonadStateOf.get, liftM, monadLift,
    MonadLift.monadLift, MonadLiftT.monadLift, hl]

/-- The production lowering fuel is positive, so `lowerWith` takes one `lowerAt` step. -/
theorem dispatchFuel_pos : 0 < Lower.dispatchFuel := by
  unfold Lower.dispatchFuel; omega

/-- The production `lowerWith` equation for the relocated typed local-get leaf when its source
hints are empty. -/
theorem lowerWith_get_local_ann (lanes : List Lower.LowerLane) (T : Typing) (st : LState)
    (x : Ident) (a : Annot) (w : String)
    (hl : st.locals.lookup x.desc = some w) :
    ((Lower.lowerWith lanes (.mk (.get x) a {})).run T).run st =
      .ok ([.localGet (.id w)], st) := by
  unfold Lower.lowerWith
  rw [← Nat.succ_pred_eq_of_pos dispatchFuel_pos]
  exact lowerAt_get_local_ann lanes _ T st x a w hl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeHCode
