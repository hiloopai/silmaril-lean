module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.GetGlobal.Defs

set_option linter.unusedSimpArgs false

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.GetGlobal

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower

theorem lanes_get (L : GC.LEnv) (hooks : LowerHooks) (T : Typing) (st : LState) (x : Ident)
    (a : Annot) (h : Hints) :
    ∀ l ∈ lanesWith L, ((l.run hooks (.mk (.get x) a h)).run T).run st = .ok (none, st) := by
  intro l hl
  simp only [lanesWith, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem lowerAt_get_global (L : GC.LEnv) (T : Typing) (st : LState) (n : Nat) (x : Ident)
    (a : Annot) (h : Hints) (hh : Hints.isEmpty h = true)
    (hl : st.locals.lookup x.desc = none) :
    ((lowerAt (lanesWith L) (n + 1) (.mk (.get x) a h)).run T).run st =
      .ok ([.globalGet (.id (T.info.remap x.desc))], st) := by
  simp only [lowerAt, lowerDescWith, Instr.desc, attachHintsLast, Instr.hints, hh]
  simp [lanesWith, ReaderT.run, StateT.run, read, MonadReader.read,
    MonadReaderOf.read, ReaderT.read, readThe, liftE, pure, ReaderT.pure,
    StateT.pure, StateT.get, Except.pure, Except.bind, bind, ReaderT.bind,
    StateT.bind, get, getThe, MonadStateOf.get, liftM, monadLift,
    MonadLift.monadLift, MonadLiftT.monadLift, hl]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.GetGlobal
