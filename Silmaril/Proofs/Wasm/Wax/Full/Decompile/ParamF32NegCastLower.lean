module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastLower.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32NegCastLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch

theorem lowerAt_negFloat_f32 (lanes : List Lower.LowerLane) (n : Nat) (T : Typing)
    (st : Lower.LState) (s : String) (op : Located UnOp) (a ai : Annot) (h hi : Hints)
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : T.valType? (.mk (.float s) ai hi) = some .f32) :
    ((Lower.lowerAt lanes (n + 1) (.mk (.unOp op (.mk (.float s) ai hi)) a h)).run T).run st =
      .ok ([.const (.f32 ("-" ++ s))], st) := by
  obtain ⟨d, l⟩ := op
  simp only at hop
  subst hop
  simp only [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Lower.operandType,
    Lower.attachHintsLast, Instr.hints, hh, ite_true]
  simp [ReaderT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind,
    StateT.bind, pure, ReaderT.pure, StateT.pure, StateT.run, Except.bind, Except.pure, hT,
    Lower.const, Lower.liftE, readThe]

theorem lowerAt_f32NegCast (lanes : List Lower.LowerLane) (n : Nat) (T : Typing)
    (st : Lower.LState) (s : String) (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints)
    (lc : Loc) (hc : Hints)
    (hhl : Lower.Hints.isEmpty hl = true) (hhc : Lower.Hints.isEmpty hc = true)
    (hT : T.valType? (.mk (.float s) ⟨#[1], li⟩ hi) = some .f32) :
    ((Lower.lowerAt lanes (n + 2)
      (.mk (.cast (.mk (.unOp ⟨.neg, lop⟩ (.mk (.float s) ⟨#[1], li⟩ hi)) ⟨#[1], lo⟩ hl)
        (.ascribed .f32)) ⟨#[2], lc⟩ hc)).run T).run st =
      .ok ([.const (.f32 ("-" ++ s))], st) :=
  Decompile.Param.lowerAt_ascribed lanes (n + 1) T st _ .f32 _ hc hhc _ _
    (lowerAt_negFloat_f32 lanes n T st s ⟨.neg, lop⟩ _ _ hl hi rfl hhl hT)

theorem lowerWith_f32NegCast (lanes : List Lower.LowerLane) (T : Typing)
    (st : Lower.LState) (s : String) (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints)
    (lc : Loc) (hc : Hints)
    (hhl : Lower.Hints.isEmpty hl = true) (hhc : Lower.Hints.isEmpty hc = true)
    (hT : T.valType? (.mk (.float s) ⟨#[1], li⟩ hi) = some .f32) :
    ((Lower.lowerWith lanes
      (.mk (.cast (.mk (.unOp ⟨.neg, lop⟩ (.mk (.float s) ⟨#[1], li⟩ hi)) ⟨#[1], lo⟩ hl)
        (.ascribed .f32)) ⟨#[2], lc⟩ hc)).run T).run st =
      .ok ([.const (.f32 ("-" ++ s))], st) := by
  unfold Lower.lowerWith
  rw [show Lower.dispatchFuel = (Lower.dispatchFuel - 2) + 2 by
    simp [Lower.dispatchFuel]]
  exact lowerAt_f32NegCast lanes _ T st s li hi lop lo hl lc hc hhl hhc hT

theorem elabWith_lowerWith_f32NegCast_bits (refs : List (String × String × Bool))
    (lanes : List Lower.LowerLane) (env : ModuleEnv) (st : State) (info : TypeInfo)
    (lst : Lower.LState) (b : BitVec 32) (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints)
    (lc : Loc) (hc : Hints)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] })
    (hhl : Lower.Hints.isEmpty hl = true) (hhc : Lower.Hints.isEmpty hc = true) :
    ∃ j st', ((elabWith (configWith refs false)
        (f32NegCastAt (Decompile.Param.floatMag 8 23 b.toNat) li hi lop lo hl lc hc)).run env).run
          st = .ok (j, st') ∧
      ((Lower.lowerWith lanes j).run { store := st'.store, info := info }).run lst =
        .ok ([.const (.f32 ("-" ++ Decompile.Param.floatMag 8 23 b.toNat))], lst) :=
  ⟨_, _, elabWith_f32NegCast_bits refs env st b li hi lop lo hl lc hc hs,
    lowerWith_f32NegCast lanes _ lst _ li hi lop lo hl lc hc hhl hhc
      (Decompile.Param.F32CastLower.valType_f32CastStore info _ li hi)⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32NegCastLower
