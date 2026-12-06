module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLit.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncWith.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs

@[expose] public section

/-! # Proofs: `lowerWith` on a typed integer literal and on its negation -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

theorem lowerWith_int (lanes : List Lower.LowerLane) (t : Typing) (st : Lower.LState)
    (s : String) (a : Annot) (h : Hints) (hh : Lower.Hints.isEmpty h = true)
    (hT : t.valType? (.mk (.int s) a h) = some .i32) :
    ((Lower.lowerWith lanes (.mk (.int s) a h)).run t).run st = .ok ([.const (.i32 s)], st) := by
  unfold Lower.lowerWith
  rw [show Lower.dispatchFuel = 99999 + 1 from rfl]
  simp only [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Lower.operandType,
    Lower.attachHintsLast, Instr.hints, hh, ite_true]
  simp [ReaderT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind,
    StateT.bind, pure, ReaderT.pure, StateT.pure, StateT.run, Except.bind, Except.pure, hT,
    Lower.const, Lower.liftE, readThe]

theorem lowerWith_negInt (lanes : List Lower.LowerLane) (t : Typing) (st : Lower.LState)
    (n : String) (op : Located UnOp) (a ai : Annot) (h hi : Hints)
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : t.valType? (.mk (.int n) ai hi) = some .i32) (hfit : Lower.negFits 32 n = true) :
    ((Lower.lowerWith lanes (.mk (.unOp op (.mk (.int n) ai hi)) a h)).run t).run st =
      .ok ([.const (.i32 ("-" ++ n))], st) := by
  unfold Lower.lowerWith
  rw [show Lower.dispatchFuel = 99999 + 1 from rfl]
  obtain ⟨d, l⟩ := op
  simp only at hop
  subst hop
  simp only [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Lower.operandType,
    Lower.attachHintsLast, Instr.hints, hh, ite_true]
  simp [ReaderT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind,
    StateT.bind, pure, ReaderT.pure, StateT.pure, StateT.run, Except.bind, Except.pure, hT, hfit,
    Lower.const, Lower.liftE, readThe]

theorem lowerWith_typedIntLit (lanes : List Lower.LowerLane) (t : Typing)
    (st : Lower.LState) (b : BitVec 32) (op : Located UnOp) (a ai : Annot) (h hi : Hints)
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : t.valType? (typedIntLeaf b a ai h hi) = some .i32) :
    ((Lower.lowerWith lanes (typedIntLit b op a ai h hi)).run t).run st =
      .ok ([.const (.i32 (Decompile.Literal.intSpelling b))], st) := by
  unfold typedIntLit Decompile.Literal.intSpelling
  unfold typedIntLeaf at hT ⊢
  by_cases hb : b.toInt < 0
  · simp only [hb, ite_true] at hT ⊢
    exact lowerWith_negInt lanes t st _ op a ai h hi hop hh hT
      (Decompile.Literal.negFits_neg (by decide) (by decide) b hb)
  · simp only [hb, ite_false] at hT ⊢
    exact lowerWith_int lanes t st _ a h hh hT

theorem mapM_singleton_run (lanes : List Lower.LowerLane) (t : Typing) (st : Lower.LState)
    (i : TypedInstr) (c : List Target.TInstr)
    (hi : ((Lower.lowerWith lanes i).run t).run st = .ok (c, st)) :
    (([i].mapM (Lower.lowerWith lanes)).run t).run st = .ok ([c], st) := by
  simp only [List.mapM_cons, List.mapM_nil]
  simp only [ReaderT.run, bind, ReaderT.bind, StateT.bind, StateT.run] at hi ⊢
  simp [hi, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind]

theorem lowerFuncWith_typedIntLit (b : BitVec 32) (store : Elab.Store) (op : Located UnOp)
    (a ai : Annot) (h hi : Hints) (hop : op.desc = .neg)
    (hh : Lower.Hints.isEmpty h = true)
    (hT : Typing.valType?
        ⟨store, { remap := (constFieldCtx b).info.remap,
                  structFields := (constFieldCtx b).info.structFields }⟩
        (typedIntLeaf b a ai h hi) = some .i32) :
    Lower.lowerFuncWith (constFieldCtx b).lanes
      ⟨store, { remap := (constFieldCtx b).info.remap,
                structFields := (constFieldCtx b).info.structFields }⟩
      (Located.noLoc "f_0") (some (Located.noLoc "t_0")) (some ⟨[], [.i32]⟩)
      [typedIntLit b op a ai h hi] [exportRun] none =
    .ok (constFuncField (Decompile.Literal.intSpelling b)) :=
  lowerFuncWith_constFuncField b _ store _ _ _
    (mapM_singleton_run _ _ _ _ _
      (lowerWith_typedIntLit _ _ _ b op a ai h hi hop hh hT)) rfl rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
