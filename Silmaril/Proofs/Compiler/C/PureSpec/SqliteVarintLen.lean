module

public import Silmaril.Compiler.C.PureSpec.Sqlite.VarintLen.Generated
import Silmaril.Compiler.C.PureSpec.ShiftCountLoop.Thms
import Silmaril.Prelude.ShiftCount.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Compiler.C.PureSpec.SqliteVarintLen

open Silmaril.Compiler.C.PureSpec
open Silmaril.Compiler.C.PureSpec.Sqlite.VarintLen
open Silmaril.Compile.C.Sem

theorem increments_bound {v : Nat} (width : v < 2^64) : program.increments v ≤ 9 := by
  apply (Prelude.ShiftCount.increments_le_iff program.shiftMinusOne v 9).2
  change v < 2^70
  omega

theorem ten_iff {v : Nat} (width : v < 2^64) :
    sqlite3VarintLen (Int.ofNat v) = 10 ↔ 2^63 ≤ v := by
  have limit := increments_bound width
  have below := Prelude.ShiftCount.increments_le_iff program.shiftMinusOne v 8
  change program.increments v ≤ 8 ↔ v < 2^63 at below
  change 1 + (program.increments v : Int) = 10 ↔ 2^63 ≤ v
  omega

theorem ninth_byte {v : Nat} (high : 2^56 ≤ v) :
    min 9 (sqlite3VarintLen (Int.ofNat v)) = 9 := by
  have below := Prelude.ShiftCount.increments_le_iff program.shiftMinusOne v 7
  change program.increments v ≤ 7 ↔ v < 2^56 at below
  change min 9 (1 + (program.increments v : Int)) = 9
  exact min_eq_left (by omega)

theorem checked (args : List Int) (domain : contract.domain args) :
    program.run 10 args = .ok (contract.result args) ∧
      contract.signature.result.inRange (contract.result args) = true := by
  cases args with
  | nil => contradiction
  | cons v tail =>
    cases tail with
    | cons _ _ => exact False.elim domain.2
    | nil =>
      have input : Scalar.u64.inRange v = true := domain.1
      have width : 0 ≤ v ∧ v < 2^64 := of_decide_eq_true input
      have bound := increments_bound (v := v.toNat) (by omega)
      have repr : (v.toNat : Int) = v := Int.toNat_of_nonneg width.1
      refine ⟨?_, ?_⟩
      · have run := ShiftCountLoop.runFrom_eq program 10 v.toNat 1
          (by omega) (by decide) (by omega)
        rw [repr] at run
        change program.run 10 [v] = .ok (1 + (program.increments v.toNat : Int))
        change (if (Scalar.u64.inRange v && Scalar.i32.inRange program.initial) = true
          then program.runFrom 10 v program.initial
          else .error (.unsupported "scalar input or initializer outside its declared type")) = _
        rw [input, show Scalar.i32.inRange program.initial = true by decide]
        exact run
      · change decide (-(2^31 : Int) ≤ 1 + (program.increments v.toNat : Int) ∧
          1 + (program.increments v.toNat : Int) < 2^31) = true
        exact decide_eq_true (by omega)

end Silmaril.Proofs.Compiler.C.PureSpec.SqliteVarintLen
