module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Cvt.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamWrites

@[expose] public section

/-! # Proofs: numeric conversions

* `checkInstr_convert`: production validation types `.convert c` as `[c.source] → [c.target]`
  (`numericType?`). `checkInstr_convert_mismatch`: on an operand of any other numeric type,
  production `checkInstr` fails.
* `node_cvt`: production `Convert.node` is `cvtWax` (through production's `Convert.convert`
  table).
* `reifiesW_cvt` and `reifiesP_cvt`: `needsUnfoldable` is true for conversions, so these are the
  generic `reifiesW_hazard` and `reifiesP_hazard`.
* `foldable_cvt_cast` and `foldable_cvt_method`: a cast result is `Convert.foldable`, and is
  hoisted by an enclosing hazard. A method result is not.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CvtP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.WritesP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeP (padStack_zero)

theorem popOk_num1 (Δ : TypeCtx) (S : List CValType) (t : NumType) :
    popOk Δ (S ++ [Ty.num t]) [Ty.num t] = true := by
  unfold popOk
  simp only [List.length_cons, List.length_nil, List.length_append]
  rcases t with t | t <;> cases t <;> simp <;> with_unfolding_all rfl

theorem popOk_ne (Δ : TypeCtx) (S : List CValType) (nt s : NumType) (h : nt ≠ s) :
    popOk Δ (S ++ [Ty.num nt]) [Ty.num s] = false := by
  unfold popOk
  simp only [List.length_cons, List.length_nil, List.length_append]
  rcases nt with t | t <;> rcases s with u | u <;> cases t <;> cases u <;>
    first | exact absurd rfl h | (simp; with_unfolding_all rfl)

theorem checkInstr_convert (C : Context) (S : List CValType) (c : ConvertOp) :
    checkInstr atomC tyOkC C (S ++ [Ty.num c.source]) (.convert c) =
      some (.normal 1 [] [Ty.num c.target]) := by
  have hp : parametricCheck? (@tyOkC C.toTypeCtx) C (S ++ [Ty.num c.source]) (.convert c) =
    none := rfl
  simp only [checkInstr, directStep, atomC, atomicA?, hp, numericCheck?, numericType?,
    Option.bind_some, finishCheck, popOk_num1]
  rfl

theorem checkInstr_convert_mismatch (C : Context) (S : List CValType) (c : ConvertOp)
    (nt : NumType) (h : nt ≠ c.source) :
    checkInstr atomC tyOkC C (S ++ [Ty.num nt]) (.convert c) = none := by
  have hp : parametricCheck? (@tyOkC C.toTypeCtx) C (S ++ [Ty.num nt]) (.convert c) = none := rfl
  simp only [checkInstr, directStep, atomC, atomicA?, hp, numericCheck?, numericType?,
    Option.bind_some, finishCheck, popOk_ne _ _ _ _ h]
  rfl

theorem node_cvt (tys : List Silmaril.Wasm.SubType) (d : Nat) (c : ConvertOp)
    (a : Wax.Full.Instr Wax.Full.Loc) :
    Convert.node tys d (.convert c) [a] [] = .ok (cvtWax c a, []) := by
  unfold cvtWax
  cases h : Convert.convert c <;> simp [Convert.node, h] <;> rfl

theorem hasParams_cvt (c : ConvertOp) (a : Wax.Full.Instr Wax.Full.Loc) :
    Convert.hasParams (cvtWax c a) = false := by
  unfold cvtWax
  cases Convert.convert c <;> rfl

theorem foldable_cvt_cast (c : ConvertOp) (a : Wax.Full.Instr Wax.Full.Loc)
    (t : Silmaril.Wasm.Wax.Full.CastType)
    (h : Convert.convert c = .inl t) : Convert.foldable (cvtWax c a) = true := by
  simp [cvtWax, h]; rfl

theorem foldable_cvt_method (c : ConvertOp) (a : Wax.Full.Instr Wax.Full.Loc) (m : String)
    (h : Convert.convert c = .inr m) : Convert.foldable (cvtWax c a) = false := by
  simp [cvtWax, h]; rfl

theorem reifiesW_cvt {C : Context} (c : ConvertOp) {ca : List Instr} {ws : List Nat}
    {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)} {wa : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesW C ca c.source ws xa pa wa) :
    ReifiesW C (ca ++ [.convert c]) c.target ws (.node (Fold.head (.convert c)) 0 [xa] [])
      (unPre pa wa) (cvtWax c (unArg wa)) :=
  reifiesW_hazard ha (checkInstr_convert C · c) (fun _ => rfl) rfl rfl
    (fun tys d a => node_cvt tys d c a) (hasParams_cvt c)

theorem reifiesP_cvt {C : Context} (c : ConvertOp) {ca : List Instr} {xa : Fold.Term}
    {pa : List (Wax.Full.Instr Wax.Full.Loc)} {wa : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesP C ca c.source xa pa wa) :
    ReifiesP C (ca ++ [.convert c]) c.target (.node (Fold.head (.convert c)) 0 [xa] [])
      (unPre pa wa) (cvtWax c (unArg wa)) :=
  reifiesP_hazard ha (checkInstr_convert C · c) (fun _ => rfl) rfl rfl
    (fun tys d a => node_cvt tys d c a) (hasParams_cvt c)

/-- A conversion after a reified operand of the wrong type fails production validation. -/
theorem checkSeq_cvt_mismatch {C : Context} (c : ConvertOp) {nt : NumType} (h : nt ≠ c.source)
    {ca : List Instr} {ws : List Nat} {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa : Wax.Full.Instr Wax.Full.Loc} (ha : ReifiesW C ca nt ws xa pa wa) (S : List CValType)
    (g : Option (List CValType)) (rest : List Instr) :
    checkSeq atomC tyOkC C S false g (ca ++ [.convert c] ++ rest) = none := by
  rw [List.append_assoc, ha.check, List.singleton_append]
  simp only [checkSeq, padFor, Bool.false_eq_true, ↓reduceIte, padStack_zero,
    checkInstr_convert_mismatch C _ c nt h]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CvtP
