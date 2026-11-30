module

public import Silmaril.Compiler.C.Compact.Scalar.Defs

public section
namespace Silmaril.Proofs.Compiler.C.CompactScalar

open Silmaril.Compiler.C.Compact.Scalar
open Silmaril.Compile.C Silmaril.Compile.C.Sem
open Silmaril.Cerberus

private theorem modulus_twice (ty : IntType) :
    (2 : Int) ^ (8 * ty.bytes) = 2 * (2 : Int) ^ (8 * ty.bytes - 1) := by
  cases ty <;> decide

private theorem half_pos (ty : IntType) : 0 < (2 : Int) ^ (8 * ty.bytes - 1) := by
  cases ty <;> decide

private theorem wrap_range (ty : IntType) (value : Int) :
    ty.inRange (C0.wrap ty.bytes ty.signed value) = true := by
  have half := half_pos ty
  have modulus := modulus_twice ty
  have lower := Int.emod_nonneg value (show (2 : Int) ^ (8 * ty.bytes) ≠ 0 by omega)
  have upper := Int.emod_lt_of_pos value (show 0 < (2 : Int) ^ (8 * ty.bytes) by omega)
  cases sign : ty.signed <;>
    simp only [IntType.inRange, C0.inRange, C0.wrap, sign, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  · exact ⟨lower, upper⟩
  · split <;> omega

private theorem wrap_id {ty : IntType} {value : Int} (valid : ty.inRange value = true) :
    C0.wrap ty.bytes ty.signed value = value := by
  have half := half_pos ty
  have modulus := modulus_twice ty
  cases sign : ty.signed
  · simp only [IntType.inRange, C0.inRange, sign, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq] at valid
    simpa [C0.wrap, sign] using Int.emod_eq_of_lt valid.1 valid.2
  · simp only [IntType.inRange, C0.inRange, sign, ↓reduceIte, decide_eq_true_eq] at valid
    simp only [C0.wrap, Bool.true_and, decide_eq_true_eq]
    by_cases nonnegative : 0 ≤ value
    · rw [Int.emod_eq_of_lt nonnegative (by omega)]
      split <;> omega
    · have shifted : (value + (2 : Int) ^ (8 * ty.bytes)) % (2 : Int) ^ (8 * ty.bytes) =
          value + (2 : Int) ^ (8 * ty.bytes) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.add_emod_right] at shifted
      rw [shifted]
      split <;> omega

private theorem c0_conv (ty : IntType) (value : Int) :
    C0.convTo (ofIntegerType ty.cInteger) value = .ok (C0.wrap ty.bytes ty.signed value) := by
  cases ty <;> rfl

theorem cast_eq_c0 (ty : IntType) (value : Int) (accepted : ty.castDefined value = true) :
    ty.cast value = C0.convTo (ofIntegerType ty.cInteger) value := by
  simp [IntType.cast, accepted]

theorem cast_inRange {ty : IntType} {value : Int} (valid : ty.inRange value = true) :
    ty.cast value = .ok value := by
  have accepted : ty.castDefined value = true := by simp [IntType.castDefined, valid]
  rw [cast_eq_c0 _ _ accepted, c0_conv, wrap_id valid]

theorem cast_unsigned {ty : IntType} (unsigned : ty.signed = false) (value : Int) :
    ty.cast value = .ok (value % (2 ^ (8 * ty.bytes) : Int)) := by
  have accepted : ty.castDefined value = true := by simp [IntType.castDefined, unsigned]
  rw [cast_eq_c0 _ _ accepted, c0_conv]
  simp [C0.wrap, unsigned]

theorem cast_signed_rejected {ty : IntType} (signed : ty.signed = true) {value : Int}
    (outside : ty.inRange value = false) :
    ty.cast value = .error (.unsupported "compact scalar signed cast outside destination range") := by
  simp [IntType.cast, IntType.castDefined, signed, outside]

theorem defined_cast (read : Nat → Option Int) (destination : IntType) (operand : ErasedExpr) :
    (ErasedExpr.cast destination operand).defined read ↔
      ∃ value, operand.eval read = .ok value ∧ destination.castDefined value = true := by
  cases h : operand.eval read with
  | error stop => simp [ErasedExpr.defined, ErasedExpr.eval, h, bind, Except.bind]
  | ok value =>
    cases accepted : destination.castDefined value <;>
      simp [ErasedExpr.defined, ErasedExpr.eval, h, IntType.cast, accepted, c0_conv, bind, Except.bind]

theorem typed_defined_cast {scope : List IntType} {source : IntType} (env : Env scope)
    (destination : IntType) (operand : Expr scope source) :
    (Expr.cast destination operand).defined env ↔
      ∃ value, operand.eval env = .ok value ∧ destination.castDefined value = true := by
  cases h : operand.eval env with
  | error failure => simp [Expr.defined, Expr.eval, h, bind, Except.bind]
  | ok value =>
    cases accepted : destination.castDefined value <;>
      simp [Expr.defined, Expr.eval, h, IntType.cast, accepted, c0_conv, bind, Except.bind]

private theorem literal_range {ty : IntType} {value : Int} (valid : ty.literalFits value = true) :
    ty.inRange value = true := by
  cases ty <;> simp only [IntType.literalFits, Bool.and_eq_true] at valid <;> simp_all

private theorem read_range {ty : IntType} {input : Option Int} {value : Int}
    (evaluated : ty.readSlot input = .ok value) : ty.inRange value = true := by
  unfold IntType.readSlot at evaluated
  split at evaluated
  · split at evaluated
    · cases evaluated
      assumption
    · contradiction
  · contradiction

private theorem cast_range {ty : IntType} {input value : Int}
    (evaluated : ty.cast input = .ok value) : ty.inRange value = true := by
  unfold IntType.cast at evaluated
  split at evaluated
  · rw [c0_conv] at evaluated
    cases evaluated
    exact wrap_range _ _
  · contradiction

theorem eval_inRange (read : Nat → Option Int) (expr : ErasedExpr) {value : Int}
    (evaluated : expr.eval read = .ok value) : expr.type.inRange value = true := by
  cases expr with
  | literal ty input =>
      simp only [ErasedExpr.eval] at evaluated
      split at evaluated
      · cases evaluated
        exact literal_range (by assumption)
      · contradiction
  | slot ty index => exact read_range evaluated
  | cast ty operand =>
      simp only [ErasedExpr.eval, bind, Except.bind] at evaluated
      split at evaluated
      · contradiction
      · exact cast_range evaluated

theorem typed_eval_inRange {scope : List IntType} {ty : IntType} (env : Env scope)
    (expr : Expr scope ty) {value : Int} (evaluated : expr.eval env = .ok value) :
    ty.inRange value = true := by
  cases expr with
  | literal _ input fits =>
    change Except.ok input = Except.ok value at evaluated
    cases evaluated
    exact literal_range fits
  | slot index => exact read_range evaluated
  | cast destination operand =>
    simp only [Expr.eval, bind, Except.bind] at evaluated
    split at evaluated
    · contradiction
    · exact cast_range evaluated

private theorem type_toAil (symbol : Nat → Sym) (expr : ErasedExpr) :
    typeOf (expr.toAil symbol) = ofIntegerType expr.type.cInteger := by
  cases expr <;> rename_i ty _ <;> cases ty <;> rfl

private theorem c0_inRange {ty : IntType} {value : Int} (valid : ty.inRange value = true) :
    C0.convTo (ofIntegerType ty.cInteger) value = .ok value := by
  rw [c0_conv, wrap_id valid]

theorem eval_toAil (read : Nat → Option Int) (symbol : Nat → Sym)
    (program : C0.Prog) (fn : C0.FunDef) (env : C0.Env)
    (readAgrees : ∀ index value, read index = some value → C0.readVar fn env (symbol index) = .ok value)
    (expr : ErasedExpr) (fuel : Nat) (enough : expr.depth ≤ fuel) {value : Int}
    (evaluated : expr.eval read = .ok value) :
    C0.evalE program fuel fn (expr.toAil symbol) env = .ok (value, env) := by
  induction expr generalizing fuel value with
  | literal ty input =>
      cases fuel with
      | zero => simp [ErasedExpr.depth] at enough
      | succ fuel =>
        have valid := eval_inRange _ _ evaluated
        simp only [ErasedExpr.eval] at evaluated
        split at evaluated
        · cases evaluated
          rw [C0.evalE.eq_2]
          simp only [type_toAil, ErasedExpr.type]
          change (do
            return (← C0.convTo (ofIntegerType ty.cInteger) input, env)) = _
          rw [c0_inRange (ty := ty) valid]
          rfl
        · contradiction
  | slot ty index =>
      cases fuel with
      | zero => simp [ErasedExpr.depth] at enough
      | succ fuel =>
        simp only [ErasedExpr.eval, IntType.readSlot] at evaluated
        split at evaluated
        · rename_i input lookup
          split at evaluated
          · cases evaluated
            rw [C0.evalE.eq_2]
            change (do return (← C0.readVar fn env (symbol index), env)) = _
            rw [readAgrees index _ lookup]
            rfl
          · contradiction
        · contradiction
  | cast ty child ih =>
      cases fuel with
      | zero => simp [ErasedExpr.depth] at enough
      | succ fuel =>
        have childEnough : child.depth ≤ fuel := by simpa [ErasedExpr.depth] using enough
        simp only [ErasedExpr.eval, bind, Except.bind] at evaluated
        split at evaluated
        · contradiction
        · rename_i input childValue
          have childRange := eval_inRange _ _ childValue
          have converted : C0.convTo (ofIntegerType ty.cInteger) input = .ok value := by
            unfold IntType.cast at evaluated
            split at evaluated
            · exact evaluated
            · contradiction
          rw [C0.evalE.eq_2]
          simp only [type_toAil, ErasedExpr.type]
          change (do
            let result ← C0.evalE program fuel fn (child.toAil symbol) env
            return (← C0.convTo (ofIntegerType ty.cInteger)
              (← C0.convTo (typeOf (child.toAil symbol)) result.1), result.2)) = _
          simp [type_toAil, ih fuel childEnough childValue, bind, Except.bind,
            c0_inRange childRange, converted, pure, Except.pure]

end Silmaril.Proofs.Compiler.C.CompactScalar
