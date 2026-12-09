module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs

@[expose] public section

/-! # Proofs: `lowerAt` on a typed `i64` literal, its negation and its ascription -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

theorem lowerAt_int_i64 (lanes : List Lower.LowerLane) (n : Nat) (t : Typing) (st : Lower.LState)
    (s : String) (a : Annot) (h : Hints) (hh : Lower.Hints.isEmpty h = true)
    (hT : t.valType? (.mk (.int s) a h) = some .i64) :
    ((Lower.lowerAt lanes (n + 1) (.mk (.int s) a h)).run t).run st =
      .ok ([.const (.i64 s)], st) := by
  simp only [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Lower.operandType,
    Lower.attachHintsLast, Instr.hints, hh, ite_true]
  simp [ReaderT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind,
    StateT.bind, pure, ReaderT.pure, StateT.pure, StateT.run, Except.bind, Except.pure, hT,
    Lower.const, Lower.liftE, readThe]

theorem lowerAt_negInt_i64 (lanes : List Lower.LowerLane) (n : Nat) (t : Typing)
    (st : Lower.LState) (s : String) (op : Located UnOp) (a ai : Annot) (h hi : Hints)
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : t.valType? (.mk (.int s) ai hi) = some .i64) (hfit : Lower.negFits 64 s = true) :
    ((Lower.lowerAt lanes (n + 1) (.mk (.unOp op (.mk (.int s) ai hi)) a h)).run t).run st =
      .ok ([.const (.i64 ("-" ++ s))], st) := by
  obtain ⟨d, l⟩ := op
  simp only at hop
  subst hop
  simp only [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Lower.operandType,
    Lower.attachHintsLast, Instr.hints, hh, ite_true]
  simp [ReaderT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind,
    StateT.bind, pure, ReaderT.pure, StateT.pure, StateT.run, Except.bind, Except.pure, hT, hfit,
    Lower.const, Lower.liftE, readThe]

theorem lowerAt_ascribed (lanes : List Lower.LowerLane) (n : Nat) (t : Typing) (st : Lower.LState)
    (v : TypedInstr) (T : ValType) (a : Annot) (h : Hints) (hh : Lower.Hints.isEmpty h = true)
    (code : List Target.TInstr) (st' : Lower.LState)
    (hv : ((Lower.lowerAt lanes n v).run t).run st = .ok (code, st')) :
    ((Lower.lowerAt lanes (n + 1) (.mk (.cast v (.ascribed T)) a h)).run t).run st =
      .ok (code, st') := by
  simp only [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Lower.attachHintsLast, Instr.hints,
    hh, ite_true]
  simp only [ReaderT.run, StateT.run] at hv
  simp [ReaderT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind,
    StateT.bind, pure, ReaderT.pure, StateT.pure, StateT.run, Except.bind, Except.pure, hv,
    Lower.liftE, readThe]

theorem two_le_dispatchFuel : 2 ≤ Lower.dispatchFuel := by
  unfold Lower.dispatchFuel; omega

theorem lowerWith_typedI64Lit (lanes : List Lower.LowerLane) (t : Typing) (st : Lower.LState)
    (b : BitVec 64) (op : Located UnOp) (a ai ac : Annot) (h hi hc : Hints)
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hhc : Lower.Hints.isEmpty hc = true)
    (hT : t.valType? (typedI64Leaf b a ai h hi) = some .i64) :
    ((Lower.lowerWith lanes (typedI64Lit b op a ai ac h hi hc)).run t).run st =
      .ok ([.const (.i64 (Decompile.Literal.intSpelling b))], st) := by
  unfold Lower.lowerWith typedI64Lit
  rw [show Lower.dispatchFuel = (Lower.dispatchFuel - 2) + 1 + 1 by
    have := two_le_dispatchFuel; omega]
  apply lowerAt_ascribed lanes (Lower.dispatchFuel - 2 + 1) t st _ .i64 ac hc hhc
  unfold typedI64Inner Decompile.Literal.intSpelling
  unfold typedI64Leaf at hT ⊢
  by_cases hb : b.toInt < 0
  · simp only [hb, ite_true] at hT ⊢
    exact lowerAt_negInt_i64 lanes (Lower.dispatchFuel - 2) t st _ op a ai h hi hop hh hT
      (Decompile.Literal.negFits_neg (by decide) (by decide) b hb)
  · simp only [hb, ite_false] at hT ⊢
    exact lowerAt_int_i64 lanes (Lower.dispatchFuel - 2) t st _ a h hh hT

theorem toInt_i64_min : (BitVec.ofInt 64 (-2 ^ 63)).toInt = -9223372036854775808 := by decide

theorem intSpelling_i64_min :
    Decompile.Literal.intSpelling (BitVec.ofInt 64 (-2 ^ 63)) = "-" ++ toString (2 ^ 63 : Nat) := by
  unfold Decompile.Literal.intSpelling
  rw [toInt_i64_min]
  rfl

theorem negFits_i64_min : Lower.negFits 64 (toString (2 ^ 63 : Nat)) = true := by
  have h := Decompile.Literal.negFits_neg (N := 64) (by decide) (by decide)
    (BitVec.ofInt 64 (-2 ^ 63)) (by rw [toInt_i64_min]; decide)
  rwa [toInt_i64_min] at h

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
