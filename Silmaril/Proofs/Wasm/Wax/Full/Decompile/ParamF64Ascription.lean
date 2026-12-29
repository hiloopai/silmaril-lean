module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F64Ascription.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.F64LitElab.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F64Ascription

open Silmaril.Wasm.Wax.Full Elab Decompile.Param
open FloatSignedLocated Decompile.Param.F64Ascription

private theorem resolve64 (l : Loc) (env : ModuleEnv) (s : State) :
    resolveValType l .f64 env s = .ok (f64, s) := by
  unfold resolveValType
  cases env.aliases.length <;> rfl

private theorem setFresh (s : Store) :
    (s.make .float).2.set s.nodes.size (.valtype f64) = (s.make (.valtype f64)).2 := by
  have h : (s.make .float).2.find s.nodes.size = s.nodes.size := by
    simp [Store.make, Store.find, Store.find.go]
  simp only [Store.set, h]
  simp [Store.make, Array.set!_eq_setIfInBounds, Array.setIfInBounds, Array.set_push]

theorem conversion (env : ModuleEnv) (st : State) (mag : String) (loc : Loc) :
    typeConversion loc st.store.nodes.size (.ascribed .f64) env
        { st with store := (st.store.make (Literal.floatType mag)).2 } =
      .ok (st.store.nodes.size + 1, { st with store := pushN st.store (.valtype f64) 2 }) := by
  have h (v : InferredType) : (st.store.make v).2.get st.store.nodes.size = v :=
    get_make_new st.store v
  unfold Literal.floatType
  split <;>
    simp only [typeConversion, resolve64, check, getT, setT, fresh,
      bind, ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
      MonadLift.monadLift, MonadLiftT.monadLift, pure, ReaderT.pure, StateT.pure, Except.bind,
      Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, h]
  · change Except.ok (((st.store.make .float).2.set st.store.nodes.size (.valtype f64)).nodes.size,
      { st with store := (((st.store.make .float).2.set st.store.nodes.size (.valtype f64)).make (.valtype f64)).2 }) = _
    rw [setFresh]
    simp [pushN, Store.make]
  · change Except.ok ((st.store.make (.valtype f64)).2.nodes.size,
      { st with store := pushN st.store (.valtype f64) 2 }) = _
    simp [Store.make]

private theorem signed (cfg : Config) (env : ModuleEnv) (st : State) (n : Nat)
    (neg : Bool) (mag : String) (lo lop li : Loc) :
    elabAt cfg (n + 2) (signedFloatAt neg mag lo lop li) env st =
      .ok (operand neg mag lo lop li st.store.nodes.size,
        { st with store := (st.store.make (Literal.floatType mag)).2 }) := by
  cases neg
  · exact F64LitElab.elabAt_float_step cfg mag lo {} (n + 1) env st
  · have leaf : elabAt cfg (n + 1) (.mk (.float mag) li {}) env st = .ok
        (.mk (.float mag) ⟨#[st.store.nodes.size], li⟩ {},
         { st with store := (st.store.make (Literal.floatType mag)).2 }) :=
      F64LitElab.elabAt_float_step cfg mag li {} n env st
    have h : (st.store.make (Literal.floatType mag)).2.get st.store.nodes.size = Literal.floatType mag :=
      get_make_new st.store _
    rw [elabAt]
    simp only [signedFloatAt, ↓reduceIte, elabDescWith, Instr.desc, Instr.info, Instr.hints,
      bind, ReaderT.bind, StateT.bind, leaf]
    simp [one, typeUnOp, getT, h, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind,
      get, getThe, MonadStateOf.get, StateT.get, annot, Instr.info, bind, ReaderT.bind, StateT.bind,
      liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, operand]
    unfold Literal.floatType
    cases Literal.isFloat32 mag <;> rfl

private theorem offered (refs : List (String × String × Bool)) (h : Hooks) (env : ModuleEnv)
    (st : State) (neg : Bool) (mag : String) (lo lop li lc : Loc) :
    (forIn (configWith refs false).lanes (none, ()) (fun (l : ElabLane)
      (_acc : Option TypedInstr × Unit) => do
        if let some r ← l.run h (source neg mag lo lop li lc) then return .done (some r, ())
        else return .yield (none, ()))) env st = .ok ((none, ()), st) := by
  cases neg <;> rfl

theorem elaborate (refs : List (String × String × Bool)) (env : ModuleEnv) (st : State)
    (neg : Bool) (mag : String) (lo lop li lc : Loc) :
    elabWith (configWith refs false) (source neg mag lo lop li lc) env st =
      .ok (typed neg mag lo lop li lc st.store.nodes.size,
        { st with store := pushN st.store (.valtype f64) 2 }) := by
  let n := dispatchFuel - 3
  have leaf := signed (configWith refs false) env st n neg mag lo lop li
  have oneCell (s : State) : one (operand neg mag lo lop li st.store.nodes.size) env s =
      .ok (st.store.nodes.size, s) := by cases neg <;> rfl
  unfold elabWith
  rw [show dispatchFuel = (n + 2) + 1 by simp [n, dispatchFuel], elabAt]
  simp only [source, elabDescWith, Instr.desc, ReaderT.bind, StateT.bind, bind]
  erw [offered]
  simp only [Except.bind, ReaderT.bind, StateT.bind, bind, leaf, oneCell, Instr.info,
    Instr.hints, conversion, pure, ReaderT.pure, StateT.pure, Except.pure, typed, annot]

theorem lower (lanes : List Lower.LowerLane) (s : Store) (info : TypeInfo) (lst : Lower.LState)
    (neg : Bool) (mag : String) (lo lop li lc : Loc) :
    Lower.lowerWith lanes (typed neg mag lo lop li lc s.nodes.size)
        { store := pushN s (.valtype f64) 2, info } lst =
      .ok ([.const (.f64 (signedText neg mag))], lst) := by
  let T : Typing := { store := pushN s (.valtype f64) 2, info }
  have value (l : Loc) : T.valType? (.mk (.float mag) ⟨#[s.nodes.size], l⟩ {}) = some .f64 := by
    have hv := pushN_get_new s f64 2 s.nodes.size (by omega) (by omega)
    simp [T, Typing.valType?, Typing.types, Instr.info, hv, InferredType.default?, Typing.unpack]
    rfl
  unfold Lower.lowerWith typed
  rw [show Lower.dispatchFuel = (Lower.dispatchFuel - 2 + 1) + 1 by simp [Lower.dispatchFuel]]
  apply lowerAt_ascribed lanes _ T lst _ .f64 _ {} rfl
  cases neg <;>
    simp only [operand, signedText, Bool.false_eq_true, ↓reduceIte, Lower.lowerAt,
      Lower.lowerDescWith, Instr.desc, Lower.operandType, Lower.attachHintsLast, Instr.hints]
  all_goals
    simp [ReaderT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, bind,
      ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, StateT.run, Except.bind,
      Except.pure, value, Lower.const, Lower.liftE, readThe, Lower.Hints.isEmpty]

theorem demote (env : ModuleEnv) (st : State) (loc : Loc) :
    let st' := { st with store := pushN st.store (.valtype f64) 2 }
    castNumeric loc (st.store.nodes.size + 1) .f32 env st' = .ok (true, st') ∧
      Lower.castInstr (.valtype .f32) .f64 .f32 = .ok (some .f32DemoteF64) := by
  have hv := pushN_get_new st.store f64 2 (st.store.nodes.size + 1) (by omega) (by omega)
  refine ⟨?_, rfl⟩
  simp only [castNumeric, getT, hv, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, pure, ReaderT.pure,
    StateT.pure, Except.pure]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F64Ascription
