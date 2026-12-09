module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerFunc

@[expose] public section

/-! # Proofs: production lowering of a direct-call node

The production dispatcher `lowerDescWith` sends a `.call` node to its lane loop. On a call whose
callee is a name `.get f` without cells, every lane before the calls lane declines it, each by
unfolding: control, numeric methods, memory, simd, gc and handlers. The calls lane
(`Calls.lowerCall`) classifies the callee as `.direct f` (`classify_dcall`). It lowers the
arguments with the dispatcher's recursion and emits `call (index remap f)`. With empty hints, the
dispatcher attaches nothing (`lowerAt_dcall`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerCall

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower

/-- A direct call `f(args)` with a name callee, as elaboration types it. -/
abbrev dcall (f : Ident) (a : Annot) (hs : Hints) (args : List TypedInstr) (ia : Annot)
    (hi : Hints) : TypedInstr :=
  .mk (.call (.mk (.get f) a hs) args) ia hi

variable (f : Ident) (a : Annot) (hs : Hints) (args : List TypedInstr) (ia : Annot) (hi : Hints)
  (h : LowerHooks)

theorem control_none : Control.lane.run h (dcall f a hs args ia hi) = pure none := rfl

theorem methods_none : Methods.lane.run h (dcall f a hs args ia hi) = pure none := by
  rfl


theorem simd_none : Simd.lane.run h (dcall f a hs args ia hi) = pure none := by
  rfl


theorem handlers_none : Handlers.lane.run h (dcall f a hs args ia hi) = pure none := by
  rfl


theorem memory_none : Memory.lane.run h (dcall f a hs args ia hi) = pure none := by
  rfl


theorem gc_none (L : GC.LEnv) : (GC.lane L).run h (dcall f a hs args ia hi) = pure none := by
  rfl


theorem classify_dcall (hc : a.cells.isEmpty = true) (T : Typing) :
    Calls.classifyTyped T (.mk (.get f) a hs) = .direct f := by
  simp only [Calls.classifyTyped, Instr.desc, Instr.info, hc]

theorem calls_some (hc : a.cells.isEmpty = true) (T : Typing) (st : LState) :
    ((Calls.lane.run h (dcall f a hs args ia {})).run T).run st =
      (((args.mapM h.lowerInstr).run T).run st).map
        fun r => (some (r.1.flatten ++ [.call (index T.info.remap f)]), r.2) := by
  simp only [Calls.lane, Calls.lower?, dcall, Calls.owns, Calls.lowerCall, Calls.hint, Instr.desc,
    ↓reduceIte]
  simp only [bind, read, readThe, MonadReaderOf.read, ReaderT.read,
    classify_dcall f a hs hc, pure, Calls.callOp, liftE, Calls.checkCarrier]
  have he : Hints.isEmpty ({} : Hints) = true := rfl
  simp only [Instr.hints, he, ↓reduceIte]
  cases hm : ((args.mapM h.lowerInstr).run T).run st with
  | error e =>
    simp only [ReaderT.run, StateT.run] at hm
    simp only [Except.map, ReaderT.run, StateT.run, StateT.map, StateT.bind, StateT.pure, hm, bind,
      Except.bind, pure, Except.pure, Functor.map, ReaderT.bind, ReaderT.pure]
  | ok r =>
    simp only [ReaderT.run, StateT.run] at hm
    simp only [Except.map, ReaderT.run, StateT.run, StateT.map, StateT.bind, StateT.pure, hm, bind,
      Except.bind, pure, Except.pure, Functor.map, ReaderT.bind, ReaderT.pure, List.append_nil]

theorem calls_eq (hc : a.cells.isEmpty = true) :
    Calls.lane.run h (dcall f a hs args ia {}) = (do
      let t ← read
      let cs ← args.mapM h.lowerInstr
      pure (some (cs.flatten ++ [.call (index t.info.remap f)]))) := by
  funext T st
  have := calls_some f a hs args ia h hc T st
  simp only [ReaderT.run, StateT.run] at this
  rw [this]
  cases hm : List.mapM h.lowerInstr args T st with
  | error e =>
    simp [Except.map, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe,
      MonadReaderOf.read, ReaderT.read, pure, StateT.pure, Except.pure, hm]
  | ok r =>
    simp [Except.map, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe,
      MonadReaderOf.read, ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, hm]

/-- **A direct-call node**: production `lowerAt` with fuel `n + 1` lowers the arguments at fuel
`n`, then emits `call $f`. -/
theorem lowerAt_dcall (L : GC.LEnv) (n : Nat) (hc : a.cells.isEmpty = true) (T : Typing)
    (st : LState) :
    ((lowerAt (lanesWith L) (n + 1) (dcall f a hs args ia {})).run T).run st =
      (((args.mapM (lowerAt (lanesWith L) n)).run T).run st).map
        fun r => (r.1.flatten ++ [.call (index T.info.remap f)], r.2) := by
  simp only [lowerAt, lowerDescWith, Instr.desc, lanesWith, List.forIn_cons, List.forIn_nil]
  simp only [control_none, methods_none, memory_none, simd_none, gc_none, handlers_none,
    calls_eq f a hs args ia _ hc, pure_bind]
  have he : Hints.isEmpty ({} : Hints) = true := rfl
  simp only [bind_assoc, pure_bind, lowerHooksOf, Instr.hints, attachHintsLast, he,
    ↓reduceIte, liftE]
  cases hm : ((List.mapM (lowerAt [Control.lane, Methods.lane, Memory.lane, Simd.lane, GC.lane L,
      Handlers.lane, Calls.lane] n) args).run T).run st with
  | error e =>
    simp only [ReaderT.run, StateT.run] at hm
    simp [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe,
      MonadReaderOf.read, ReaderT.read, pure, StateT.pure, Except.pure, hm, Except.map]
  | ok r =>
    simp only [ReaderT.run, StateT.run] at hm
    simp [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe,
      MonadReaderOf.read, ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, hm,
      Except.map]

/-- With the identity remap, the emitted call is `tcall j`. -/
theorem lowerAt_dcall_tcall (L : GC.LEnv) (n j : Nat) (l : Loc) (hc : a.cells.isEmpty = true)
    (T : Typing) (hremap : ∀ x, T.info.remap x = x) (st : LState) :
    ((lowerAt (lanesWith L) (n + 1)
        (dcall ⟨Silmaril.Wasm.Wax.Full.Decompile.Convert.funcName j, l⟩ a hs args ia {})).run T).run
        st =
      (((args.mapM (lowerAt (lanesWith L) n)).run T).run st).map
        fun r => (r.1.flatten ++ [Silmaril.Wasm.Wax.Full.Decompile.Param.tcall j], r.2) := by
  rw [lowerAt_dcall _ _ _ _ _ L n hc T st]
  simp [index, hremap, Silmaril.Wasm.Wax.Full.Decompile.Param.tcall]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerCall
