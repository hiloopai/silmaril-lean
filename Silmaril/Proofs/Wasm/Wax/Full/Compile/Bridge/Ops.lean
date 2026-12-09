module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Types
import Mathlib.Tactic.CasesM

public section

/-! # Bridge: inverse laws for the operator tables

Every operator family of either side, checked by exhausting its finitely many
operator/shape/sign combinations.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Bridge
open Silmaril.Wasm (Instr)

/-! ## Core to target to Core -/

theorem intUn_back {ty : Silmaril.Wasm.IntType} {op : Silmaril.Wasm.IntUnOp} {t : Target.BInstr}
    (h : toTargetIntUn ty op = .ok t) : toCoreInstr t = .ok (.intUnOp ty op) := by
  cases_type* Silmaril.Wasm.IntType Silmaril.Wasm.IntUnOp Silmaril.Wasm.PackSize <;>
    simp [toTargetIntUn, intNumOp] at h <;> subst h <;> rfl

theorem intBin_back (ty : Silmaril.Wasm.IntType) (op : Silmaril.Wasm.IntBinOp) :
    toCoreInstr (.binOp (intNumOp ty (toTargetIntBin op))) = .ok (.intBinOp ty op) := by
  cases_type* Silmaril.Wasm.IntType Silmaril.Wasm.IntBinOp Silmaril.Wasm.Signedness <;> rfl

theorem intRel_back (ty : Silmaril.Wasm.IntType) (op : Silmaril.Wasm.IntRelOp) :
    toCoreInstr (.binOp (intNumOp ty (toTargetIntRel op))) = .ok (.intRelOp ty op) := by
  cases_type* Silmaril.Wasm.IntType Silmaril.Wasm.IntRelOp Silmaril.Wasm.Signedness <;> rfl

theorem intTest_back (ty : Silmaril.Wasm.IntType) :
    toCoreInstr (.unOp (intNumOp ty .eqz)) = .ok (.intTestOp ty .eqz) := by
  cases ty <;> rfl

theorem floatUn_back (ty : Silmaril.Wasm.FloatType) (op : Silmaril.Wasm.FloatUnOp) :
    toCoreInstr (.unOp (floatNumOp ty (toTargetFloatUn op))) = .ok (.floatUnOp ty op) := by
  cases_type* Silmaril.Wasm.FloatType Silmaril.Wasm.FloatUnOp <;> rfl

theorem floatBin_back (ty : Silmaril.Wasm.FloatType) (op : Silmaril.Wasm.FloatBinOp) :
    toCoreInstr (.binOp (floatNumOp ty (toTargetFloatBin op))) = .ok (.floatBinOp ty op) := by
  cases_type* Silmaril.Wasm.FloatType Silmaril.Wasm.FloatBinOp <;> rfl

theorem floatRel_back (ty : Silmaril.Wasm.FloatType) (op : Silmaril.Wasm.FloatRelOp) :
    toCoreInstr (.binOp (floatNumOp ty (toTargetFloatRel op))) = .ok (.floatRelOp ty op) := by
  cases_type* Silmaril.Wasm.FloatType Silmaril.Wasm.FloatRelOp <;> rfl

theorem convert_back (op : Silmaril.Wasm.ConvertOp) :
    toCoreInstr (toTargetConvert op) = .ok (.convert op) := by
  cases_type* Silmaril.Wasm.ConvertOp Silmaril.Wasm.IntType Silmaril.Wasm.FloatType
    Silmaril.Wasm.Signedness <;> rfl

theorem vecIntUn_back {s : Silmaril.Wasm.IntShape} {op : Silmaril.Wasm.VecIntUnOp}
    {t : Target.BInstr} (h : toTargetVecIntUn s op = .ok t) :
    toCoreInstr t = .ok (.vecIntUnOp s op) := by
  cases_type* Silmaril.Wasm.IntShape Silmaril.Wasm.VecIntUnOp <;>
    simp [toTargetVecIntUn] at h <;> subst h <;> rfl

theorem vecFloatUn_back (s : Silmaril.Wasm.FloatShape) (op : Silmaril.Wasm.FloatUnOp) :
    toCoreInstr (toTargetVecFloatUn s op) = .ok (.vecFloatUnOp s op) := by
  cases_type* Silmaril.Wasm.FloatShape Silmaril.Wasm.FloatUnOp <;> rfl

theorem vecIntBin_back {s : Silmaril.Wasm.IntShape} {op : Silmaril.Wasm.VecIntBinOp}
    {t : Target.BInstr} (h : toTargetVecIntBin s op = .ok t) :
    toCoreInstr t = .ok (.vecIntBinOp s op) := by
  cases_type* Silmaril.Wasm.IntShape Silmaril.Wasm.VecIntBinOp Silmaril.Wasm.Signedness <;>
    simp [toTargetVecIntBin, toTargetVecIntBin.small, intShapeSmall] at h <;> subst h <;> rfl

theorem vecFloatBin_back (s : Silmaril.Wasm.FloatShape) (op : Silmaril.Wasm.VecFloatBinOp) :
    toCoreInstr (toTargetVecFloatBin s op) = .ok (.vecFloatBinOp s op) := by
  cases_type* Silmaril.Wasm.FloatShape Silmaril.Wasm.VecFloatBinOp <;> rfl

theorem vecIntRel_back {s : Silmaril.Wasm.IntShape} {op : Silmaril.Wasm.IntRelOp}
    {t : Target.BInstr} (h : toTargetVecIntRel s op = .ok t) :
    toCoreInstr t = .ok (.vecIntRelOp s op) := by
  cases_type* Silmaril.Wasm.IntShape Silmaril.Wasm.IntRelOp Silmaril.Wasm.Signedness <;>
    simp [toTargetVecIntRel, toTargetVecIntRel.ord] at h <;> subst h <;> rfl

theorem vecFloatRel_back (s : Silmaril.Wasm.FloatShape) (op : Silmaril.Wasm.FloatRelOp) :
    toCoreInstr (toTargetVecFloatRel s op) = .ok (.vecFloatRelOp s op) := by
  cases_type* Silmaril.Wasm.FloatShape Silmaril.Wasm.FloatRelOp <;> rfl

theorem vecExtUn_back {a b : Silmaril.Wasm.IntShape} {op : Silmaril.Wasm.VecExtUnOp}
    {t : Target.BInstr} (h : toTargetVecExtUn a b op = .ok t) :
    toCoreInstr t = .ok (.vecExtUnOp a b op) := by
  cases_type* Silmaril.Wasm.IntShape Silmaril.Wasm.VecExtUnOp Silmaril.Wasm.Signedness <;>
    simp [toTargetVecExtUn] at h <;> subst h <;> rfl

theorem vecExtBin_back {a b : Silmaril.Wasm.IntShape} {op : Silmaril.Wasm.VecExtBinOp}
    {t : Target.BInstr} (h : toTargetVecExtBin a b op = .ok t) :
    toCoreInstr t = .ok (.vecExtBinOp a b op) := by
  cases_type* Silmaril.Wasm.IntShape Silmaril.Wasm.VecExtBinOp Silmaril.Wasm.Signedness
    Silmaril.Wasm.Half <;>
    simp [toTargetVecExtBin, toTargetVecExtBin.mul] at h <;> subst h <;> rfl

theorem vecExtTern_back {a b : Silmaril.Wasm.IntShape} {op : Silmaril.Wasm.VecExtTernOp}
    {t : Target.BInstr} (h : toTargetVecExtTern a b op = .ok t) :
    toCoreInstr t = .ok (.vecExtTernOp a b op) := by
  cases_type* Silmaril.Wasm.IntShape Silmaril.Wasm.VecExtTernOp <;>
    simp [toTargetVecExtTern] at h
  subst h; rfl

theorem vecNarrow_back {a b : Silmaril.Wasm.IntShape} {g : Silmaril.Wasm.Signedness}
    {t : Target.BInstr} (h : toTargetVecNarrow a b g = .ok t) :
    toCoreInstr t = .ok (.vecNarrow a b g) := by
  cases_type* Silmaril.Wasm.IntShape Silmaril.Wasm.Signedness <;>
    simp [toTargetVecNarrow] at h <;> subst h <;> rfl

theorem vecConvert_back {a b : Silmaril.Wasm.Shape} {op : Silmaril.Wasm.VecConvertOp}
    {t : Target.BInstr} (h : toTargetVecConvert a b op = .ok t) :
    toCoreInstr t = .ok (.vecConvert a b op) := by
  cases_type* Silmaril.Wasm.Shape Silmaril.Wasm.IntShape Silmaril.Wasm.FloatShape
    Silmaril.Wasm.VecConvertOp Silmaril.Wasm.Signedness Silmaril.Wasm.Half Option Bool <;>
    simp [toTargetVecConvert] at h <;> subst h <;> rfl

/-! ## Target to Core to target -/

theorem unOp_back {op : Target.NumOp Target.IntUnOp Target.FloatUnOp} {i : Instr}
    (h : toCoreUnOp op = .ok i) : toTargetInstr i = .ok (.unOp op) := by
  cases_type* Target.NumOp Target.IntUnOp Target.FloatUnOp Target.FloatKind Target.IntKind
    Target.Signage Target.NarrowWidth <;>
    simp [toCoreUnOp, toCoreIntUn, toCoreFloatUn] at h <;> subst h <;> rfl

theorem binOp_back (op : Target.NumOp Target.IntBinOp Target.FloatBinOp) :
    toTargetInstr (toCoreBinOp op) = .ok (.binOp op) := by
  cases_type* Target.NumOp Target.IntBinOp Target.FloatBinOp Target.Signage <;> rfl

theorem vecUn_back {op : Target.VecUnOp} {i : Instr}
    (h : toCoreVecUn op = .ok i) : toTargetInstr i = .ok (.vecUnOp op) := by
  cases_type* Target.VecUnOp Target.VecShape Target.FloatKind Target.Signage Target.Half
    Target.NarrowWidth Target.SmallInt <;>
    simp [toCoreVecUn, toCoreShape] at h <;> subst h <;> rfl

theorem vecBin_back {op : Target.VecBinOp} {i : Instr}
    (h : toCoreVecBin op = .ok i) : toTargetInstr i = .ok (.vecBinOp op) := by
  cases_type* Target.VecBinOp Target.VecShape Target.FloatKind Target.Signage Option
    Target.NarrowWidth Target.SmallInt <;>
    simp [toCoreVecBin, toCoreVecBin.minMax, toCoreVecBin.cmp, toCoreVecBin.extMul,
      toCoreVecBin.relaxed, toCoreShape] at h <;> subst h <;> rfl

theorem vecTern_back {op : Target.VecTernOp} {i : Instr}
    (h : toCoreVecTern op = .ok i) : toTargetInstr i = .ok (.vecTernOp op) := by
  cases_type* Target.VecTernOp Target.VecShape Target.FloatKind <;>
    simp [toCoreVecTern, toCoreShape] at h <;> subst h <;> rfl

theorem vecTest_back {op : Target.VecTestOp} {i : Instr}
    (h : toCoreVecTest op = .ok i) : toTargetInstr i = .ok (.vecTest op) := by
  cases_type* Target.VecTestOp Target.VecShape <;>
    simp [toCoreVecTest, toCoreShape] at h <;> subst h <;> rfl

theorem vecShift_back {op : Target.VecShiftOp} {i : Instr}
    (h : toCoreVecShift op = .ok i) : toTargetInstr i = .ok (.vecShift op) := by
  cases_type* Target.VecShiftOp Target.VecShape Target.Signage <;>
    simp [toCoreVecShift, toCoreShape] at h <;> subst h <;> rfl

theorem vecBitmask_back {s : Target.VecShape} {i : Instr}
    (h : toCoreVecBitmask s = .ok i) : toTargetInstr i = .ok (.vecBitmask s) := by
  cases s <;> simp [toCoreVecBitmask, toCoreShape] at h <;> subst h <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge
