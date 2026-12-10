module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumBinElab.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs

@[expose] public section

/-! # Proofs: production elaboration of a numeric binary operator, every type and operator -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNumBinElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param.NumBinElab

theorem typeBinOp_num (op : Located BinOp) (T : IValType) (hT : NumVT T.typ)
    (hop : NumBinOk T.typ op.desc = true) (ca cb : Cell) (env : ModuleEnv) (s : State)
    (hta : s.store.get ca = .valtype T) (htb : s.store.get cb = .valtype T) :
    ((typeBinOp op ca cb).run env).run s =
      .ok ((numBinStep op.desc T s.store ca cb).1,
        { s with store := (numBinStep op.desc T s.store ca cb).2 }) := by
  obtain ⟨typ, al⟩ := T
  obtain ⟨odesc, oloc⟩ := op
  simp only [NumVT] at hT
  simp only at hop ⊢
  rcases hT with rfl | rfl | rfl | rfl <;> cases odesc <;> (try (rename_i x; cases x)) <;>
    simp [NumBinOk, isIntTy] at hop <;>
    simp [numBinStep, typeBinOp, checkNum, checkInt, checkFloat, mergeT, i32Cell, fresh,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, getT, get, getThe,
      MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
      ReaderT.bind, StateT.bind, Except.bind, bind, pure, ReaderT.pure, StateT.pure, Except.pure,
      ReaderT.run, StateT.run, hta, htb, InferredType.isAbstract, isI32, isI64, isF32, isF64, isRefVT]

theorem elabAt_binOp (cfg : Config) (n : Nat) (op : Located BinOp) (a b : Instr Loc)
    (info : Loc) (hints : Hints) (env : ModuleEnv) (s s1 s2 : State) (a' b' : TypedInstr)
    (ca cb : Cell) (T : IValType) (hT : NumVT T.typ) (hop : NumBinOk T.typ op.desc = true)
    (ha : ((elabAt cfg n a).run env).run s = .ok (a', s1)) (hca : a'.info.cells = #[ca])
    (hb : ((elabAt cfg n b).run env).run s1 = .ok (b', s2)) (hcb : b'.info.cells = #[cb])
    (hta : s2.store.get ca = .valtype T) (htb : s2.store.get cb = .valtype T) :
    ((elabAt cfg (n + 1) (.mk (.binOp op a b) info hints)).run env).run s =
      .ok (.mk (.binOp op a' b') (annot #[(numBinStep op.desc T s2.store ca cb).1] info) hints,
        { s2 with store := (numBinStep op.desc T s2.store ca cb).2 }) := by
  have htb' := typeBinOp_num op T hT hop ca cb env s2 hta htb
  simp only [ReaderT.run, StateT.run] at ha hb htb'
  simp only [elabAt, elabDescWith, Instr.desc, Instr.info, Instr.hints, ReaderT.run, StateT.run]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, ha, hb, one, hca, hcb]
  simp only [pure, ReaderT.pure, StateT.pure, Except.pure, getT, get, getThe, MonadStateOf.get,
    liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift]
  obtain ⟨odesc, oloc⟩ := op
  obtain ⟨typ, al⟩ := T
  simp only [NumVT] at hT
  rcases hT with rfl | rfl | rfl | rfl <;> cases odesc <;>
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, StateT.get, ReaderT.pure, StateT.pure,
      pure, Except.pure, htb', hta, htb, Bool.or_false] <;> rfl

/-- **Elaboration and lowering agree on the operator family**: every operator `NumBinOk` admits
at a numeric type has a production Wasm instruction there. -/
theorem binop_ok (vt : ValType) (hT : NumVT vt) (op : BinOp) (hop : NumBinOk vt op = true) :
    ∃ ins, Lower.binop op vt = .ok ins := by
  simp only [NumVT] at hT
  rcases hT with rfl | rfl | rfl | rfl <;> cases op <;> (try (rename_i x; cases x)) <;>
    simp [NumBinOk, isIntTy] at hop <;> exact ⟨_, rfl⟩

/-- **The lowering step** of a typed numeric binary node: the operands' code, then the operator's
Wasm instruction at the left operand's value type. -/
theorem lowerAt_binOp (lanes : List Lower.LowerLane) (n : Nat) (T : Typing) (st st1 st2 : Lower.LState)
    (op : Located BinOp) (a b : TypedInstr) (ann : Annot) (h : Hints)
    (hh : Lower.Hints.isEmpty h = true) (vt : ValType) (hT : NumVT vt)
    (hva : T.valType? a = some vt) (ins : Target.TInstr) (hins : Lower.binop op.desc vt = .ok ins)
    (ca cb : List Target.TInstr)
    (hla : ((Lower.lowerAt lanes n a).run T).run st = .ok (ca, st1))
    (hlb : ((Lower.lowerAt lanes n b).run T).run st1 = .ok (cb, st2)) :
    ((Lower.lowerAt lanes (n + 1) (.mk (.binOp op a b) ann h)).run T).run st =
      .ok (ca ++ cb ++ [ins], st2) := by
  simp only [ReaderT.run, StateT.run] at hla hlb
  simp only [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Instr.hints, Lower.attachHintsLast, hh]
  simp only [NumVT] at hT
  rcases hT with rfl | rfl | rfl | rfl <;>
  simp_all [ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read,
    readThe, Lower.liftE, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, bind,
    ReaderT.bind, StateT.bind, Lower.operandType]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNumBinElab
