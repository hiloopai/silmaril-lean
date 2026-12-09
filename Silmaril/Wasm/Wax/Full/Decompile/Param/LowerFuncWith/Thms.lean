module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerConstOut.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFieldCtx.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerFuncWith

/-! # `lowerFuncWith` on the constant template's function, parameterized by its body

The driver lowers `f_0` with `Lower.lowerFuncWith` (`lowerModuleAll_constAst_out`). Whatever the
typed body and store (they come from elaboration, which is not evaluated here):

* `lowerFuncWith_const`: if the body's lowering (`typed.mapM (lowerWith lanes)`, from the empty
  lowering state) returns `(code, st)`, the field is `f_0` with type use `t_0` and signature
  `() → i32`, locals `st.allocated.reverse`, body `code.flatten`, export `run`, no priority;
* `lowerFuncWith_constFuncField`: so when the body lowers to the single `i32.const s` with no
  allocated local, the field is exactly `constFuncField s`.

This reduces the elaboration-lane premise `hL` to premises about body lowering only: the body
run must return some `(code, st)` (`hB`), and that result must satisfy two postconditions,
`code.flatten = [.const (.i32 s)]` (`hcode`) and `st.allocated = []` (`hst`). The `exports`,
`compilationPriority`, type-use and signature parts are evaluated on the production
definitions; the body run and its postconditions are premises.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem lowerFuncWith_const (b : BitVec 32) (typed : List TypedInstr) (store : Elab.Store)
    (code : List (List Target.TInstr)) (st : Lower.LState)
    (hB : ((typed.mapM (Lower.lowerWith (constFieldCtx b).lanes)).run
        ⟨store, { remap := (constFieldCtx b).info.remap,
                  structFields := (constFieldCtx b).info.structFields }⟩).run
        { retLabel := none, labels := [] } = .ok (code, st)) :
    Lower.lowerFuncWith (constFieldCtx b).lanes
      ⟨store, { remap := (constFieldCtx b).info.remap,
                structFields := (constFieldCtx b).info.structFields }⟩
      (Located.noLoc "f_0") (some (Located.noLoc "t_0")) (some ⟨[], [.i32]⟩) typed [exportRun] none =
    .ok (.func (some "f_0") (some (.id "t_0"), some ⟨#[], #[.i32]⟩) st.allocated.reverse
      code.flatten ["run"] none) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerFuncWith_const b typed store code st hB

theorem lowerFuncWith_constFuncField (b : BitVec 32) (typed : List TypedInstr) (store : Elab.Store)
    (code : List (List Target.TInstr)) (st : Lower.LState) (s : String)
    (hB : ((typed.mapM (Lower.lowerWith (constFieldCtx b).lanes)).run
        ⟨store, { remap := (constFieldCtx b).info.remap,
                  structFields := (constFieldCtx b).info.structFields }⟩).run
        { retLabel := none, labels := [] } = .ok (code, st))
    (hcode : code.flatten = [.const (.i32 s)]) (hst : st.allocated = []) :
    Lower.lowerFuncWith (constFieldCtx b).lanes
      ⟨store, { remap := (constFieldCtx b).info.remap,
                structFields := (constFieldCtx b).info.structFields }⟩
      (Located.noLoc "f_0") (some (Located.noLoc "t_0")) (some ⟨[], [.i32]⟩) typed [exportRun] none =
    .ok (constFuncField s) := by
  rw [lowerFuncWith_const b typed store code st hB, hcode, hst]; rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
