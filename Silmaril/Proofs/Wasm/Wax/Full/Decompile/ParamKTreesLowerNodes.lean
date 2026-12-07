module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs

@[expose] public section

/-! # Proofs: generic production lowering equations, one per typed constructor -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerNodes

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower

theorem lowerAt_getLocal (lanes : List LowerLane) (n : Nat) (T : Typing) (st : LState)
    (x : Ident) (a : Annot) (h : Hints) (hh : Hints.isEmpty h = true) (w : String)
    (hl : st.locals.lookup x.desc = some w) :
    ((lowerAt lanes (n + 1) (.mk (.get x) a h)).run T).run st = .ok ([.localGet (.id w)], st) := by
  simp only [lowerAt, lowerDescWith, Instr.desc, Instr.hints, attachHintsLast, hh]
  simp [ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read,
    readThe, liftE, pure, ReaderT.pure, StateT.pure, StateT.get, Except.pure, Except.bind, bind,
    ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get, liftM, monadLift,
    MonadLift.monadLift, MonadLiftT.monadLift, hl]

theorem lowerAt_binOp (lanes : List LowerLane) (n : Nat) (T : Typing) (st0 st1 st2 : LState)
    (op : Located BinOp) (ta tb : TypedInstr) (an : Annot) (h : Hints)
    (hh : Hints.isEmpty h = true) (ty : ValType) (hT : T.valType? ta = some ty)
    (hnr : ∀ r, ty ≠ .ref r) (ins : Target.TInstr) (hb : binop op.desc ty = .ok ins)
    (ca cb : List Target.TInstr)
    (ea : ((lowerAt lanes n ta).run T).run st0 = .ok (ca, st1))
    (eb : ((lowerAt lanes n tb).run T).run st1 = .ok (cb, st2)) :
    ((lowerAt lanes (n + 1) (.mk (.binOp op ta tb) an h)).run T).run st0 =
      .ok (ca ++ cb ++ [ins], st2) := by
  simp only [ReaderT.run, StateT.run] at ea eb
  simp only [lowerAt, lowerDescWith, Instr.desc, Instr.hints, attachHintsLast, hh]
  cases ty with
  | ref r => exact absurd rfl (hnr r)
  | _ =>
    simp_all [ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read,
      readThe, liftE, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, bind,
      ReaderT.bind, StateT.bind, operandType]

theorem control_method (hk : LowerHooks) (ta : TypedInstr) (m : Ident) (am an : Annot)
    (hm h : Hints) (args : List TypedInstr) :
    Control.lane.run hk (.mk (.call (.mk (.structGet ta m) am hm) args) an h) = pure none := rfl

theorem methods_method (hk : LowerHooks) (ta : TypedInstr) (m : Ident) (am an : Annot)
    (hm h : Hints) (args : List TypedInstr) (T : Typing) (st0 st1 st2 : LState)
    (hn : Methods.numericMethods.contains m.desc = true) (ty : ValType)
    (hT : T.valType? ta = some ty) (hnr : ∀ r, ty ≠ .ref r) (ins : Target.TInstr)
    (hi : Methods.methodInstr m.desc ty = some ins) (ca : List Target.TInstr)
    (cs : List (List Target.TInstr))
    (ea : ((hk.lowerInstr ta).run T).run st0 = .ok (ca, st1))
    (es : ((args.mapM hk.lowerInstr).run T).run st1 = .ok (cs, st2)) :
    ((Methods.lane.run hk (.mk (.call (.mk (.structGet ta m) am hm) args) an h)).run T).run st0 =
      .ok (some (ca ++ cs.flatten ++ [ins]), st2) := by
  simp only [ReaderT.run, StateT.run] at ea es
  cases ty with
  | ref r => exact absurd rfl (hnr r)
  | _ =>
    simp_all [Methods.lane, Methods.lowerLane, Instr.desc, ReaderT.run, StateT.run, read,
      MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe, pure, ReaderT.pure,
      StateT.pure, Except.pure, Except.bind, bind, ReaderT.bind, StateT.bind, operandType]

theorem lowerAt_method (L : GC.LEnv) (n : Nat) (ta : TypedInstr) (m : Ident) (am an : Annot)
    (hm h : Hints) (hh : Hints.isEmpty h = true) (args : List TypedInstr) (T : Typing)
    (st0 st1 st2 : LState) (hn : Methods.numericMethods.contains m.desc = true) (ty : ValType)
    (hT : T.valType? ta = some ty) (hnr : ∀ r, ty ≠ .ref r) (ins : Target.TInstr)
    (hi : Methods.methodInstr m.desc ty = some ins) (ca : List Target.TInstr)
    (cs : List (List Target.TInstr))
    (ea : ((lowerAt (lanesWith L) n ta).run T).run st0 = .ok (ca, st1))
    (es : ((args.mapM (lowerAt (lanesWith L) n)).run T).run st1 = .ok (cs, st2)) :
    ((lowerAt (lanesWith L) (n + 1) (.mk (.call (.mk (.structGet ta m) am hm) args) an h)).run
        T).run st0 =
      .ok (ca ++ cs.flatten ++ [ins], st2) := by
  have e := methods_method (lowerHooksOf (lowerAt (lanesWith L) n)) ta m am an hm h args T st0
    st1 st2 hn ty hT hnr ins hi ca cs ea es
  simp only [ReaderT.run, StateT.run, lanesWith] at e
  simp only [lowerAt, lowerDescWith, Instr.desc, lanesWith, List.forIn_cons, control_method,
    pure_bind]
  simp [ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe,
    liftE, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, bind, ReaderT.bind,
    StateT.bind, e, attachHintsLast, Instr.hints, hh]

theorem lowerAt_int (lanes : List LowerLane) (n : Nat) (T : Typing) (st : LState) (s : String)
    (a : Annot) (h : Hints) (hh : Hints.isEmpty h = true) (ty : ValType)
    (hT : T.valType? (.mk (.int s) a h) = some ty) (ins : Target.TInstr)
    (hc : Lower.const ty s = .ok ins) :
    ((lowerAt lanes (n + 1) (.mk (.int s) a h)).run T).run st = .ok ([ins], st) := by
  simp only [lowerAt, lowerDescWith, Instr.desc, operandType, attachHintsLast, Instr.hints, hh,
    ite_true]
  simp [ReaderT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind,
    StateT.bind, pure, ReaderT.pure, StateT.pure, StateT.run, Except.bind, Except.pure, hT, hc,
    liftE, readThe]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerNodes
