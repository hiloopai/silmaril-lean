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

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeHCode
